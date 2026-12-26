/* Koa — Create: record an idea, keep it, and be told its key, chords and notes, with uke shapes for every chord.
   Ported from Fretloom (the guitar book): its Song Compass engines (PitchEngine, ChordFinder, KeyFinder, Suggest's
   next-move counting), its memo reader and its iPad Create page. The engines are unchanged; MemoRead steers them to the
   ukulele's range, and every shape and neck comes from Koa (window.KoaCreate.view(el, api)). */
(() => {
'use strict';
let api = null;
const PitchEngine = (() => {
  'use strict';

  // Spelled the way the book spells them (app.template.html, SH). Phase 2 will re-spell by key.
  const NAMES = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];

  const DEFAULTS = {
    minFreq: 70,          // a little under low E (82.4 Hz), so drop-D (73.4 Hz) still reads
    maxFreq: 1400,        // a little over the 24th fret of the high E (1319 Hz)
    threshold: 0.15,      // YIN's dip threshold: lower = stricter, fewer octave mistakes, more misses
    octaveRatio: 0.3,     // double the period wins if it matches about 3x better (see step 3b)
    octaveFloor: 0.004,   // ...unless the first match was already near-perfect. Both tuned on 83 real recordings
    octaveEnergy: 0.0025, // ...and only if the lower note's odd harmonics are really there (power ratio)
    subharmonics: [2, 3], // periods to second-guess: double (octave errors) and triple (twelfth errors)
    twelfthEnergy: 20,    // a triple period needs this many times more in-between energy than an octave (swept
                          // 5–300: 20 fixes a low A read as E4 at almost no cost; 5 adds false notes)
    minClarity: 0.8,      // below this we say "not sure" rather than show a wrong note
    holdFrames: 3,        // a new note must repeat this many frames (~50 ms) before it's shown
    releaseMs: 140,       // silence/uncertainty this long ends the current note
    minNoteMs: 60,        // a note event shorter than this is dropped as a blip
    historySize: 16,
    bufferSize: 4096,     // samples copied from the (filtered) mic each frame, for pitch
    rawSize: 0,           // >0: also tap the UNfiltered mic (8192 for chords) and emit it as 'raw'
    absGate: 0.0015,      // the gate never drops below this loudness (RMS), whatever the room. Was 0.006: a
                          // quiet player lost over half their notes (GuitarSet at 1/4 volume: 41% → 76% found)
    gateRatio: 2,         // ...and otherwise sits this many times above the room's own background
    adaptTuning: false,   // name notes relative to the guitar's own tuning (see createAnalyzer); a tuner
                          // must leave this off, the Song Compass turns it on
    highpass: 180,        // the mic chain's filters (Hz); the tests apply the same ones (test-samples.js).
                          // 180, not 60: body boom and ringing low strings muddy the pitch (GuitarSet
                          // solos 78.6% → 82.1%); low E still reads, from its overtones
    lowpass: 2200,
    context: null,        // optional () => AudioContext, to share the host page's (the book's audio())
    windowSize: 1536,     // samples YIN looks at (the newest ones): low E still fits; swept 1536/2048/3072
    onsetRatio: 2.5,      // a pluck = the newest ~16 ms is this many times louder than just before
    onsetHoldMs: 90,      // a pluck counts for this long (the pitch takes a few frames to come clear)
    minRepeatMs: 90,      // a re-pluck of the same note sooner than this is the same pluck
    a4: 440,
  };

  /* ------------------------------------------------------------------ YIN
     YIN (de Cheveigné & Kawahara, 2002) finds the period of a wave: the time until it repeats.

     Step 1, the difference function. For each candidate lag `tau` (a shift in samples), slide the
     wave against itself and add up the squared gaps:  d(tau) = Σ (x[j] - x[j+tau])².
     If the wave repeats every `tau` samples, the copy lands on top of the original and d(tau) ≈ 0.

     Step 2, normalise. Plain d(tau) also dips at 2×, 3×... the true period (the wave repeats there
     too) and is always 0 at tau = 0. YIN divides each d(tau) by the running average of all the
     d values before it:  d'(tau) = d(tau) · tau / Σ_{k=1..tau} d(k).  Now d' starts at 1, and a
     dip only counts if it is deep compared with everything before it.

     Step 3, the absolute threshold. Take the FIRST lag where d' drops under the threshold (then
     slide to the bottom of that dip). Taking the first, not the deepest, is what stops "octave
     errors": the true period is the earliest good match; 2× the period is a later, equally good one.

     Step 4, parabolic interpolation. The real period rarely falls on a whole sample. Fit a parabola
     through the dip and its two neighbours and take its lowest point: sub-sample accuracy, which is
     what makes the cents reading trustworthy.

     Clarity = 1 - d'(tau): 1 is a perfect repeat, 0 is noise. That is our confidence. */
  function yin(buf, sampleRate, opts = {}) {
    const o = {...DEFAULTS, ...opts};
    const tauMin = Math.max(2, Math.floor(sampleRate / o.maxFreq));
    // the comparison window must hold at least one full period of the lowest note, plus the shift
    const tauMax = Math.min(Math.ceil(sampleRate / o.minFreq), Math.floor(buf.length / 2));
    const W = buf.length - tauMax;                       // how many samples each comparison sums over
    if (tauMax <= tauMin + 2 || W < tauMax) return null;

    // Step 1 + 2 together: difference function, then cumulative-mean normalisation
    const dp = new Float32Array(tauMax + 1);
    dp[0] = 1;
    let running = 0;
    for (let tau = 1; tau <= tauMax; tau++) {
      let sum = 0;
      for (let j = 0; j < W; j++) { const g = buf[j] - buf[j + tau]; sum += g * g; }
      running += sum;
      dp[tau] = running > 0 ? sum * tau / running : 1;
    }

    // Step 3: first dip under the threshold (inside the guitar's range), walked to its bottom
    let tau = -1;
    for (let t = tauMin; t < tauMax; t++) {
      if (dp[t] < o.threshold) {
        while (t + 1 < tauMax && dp[t + 1] < dp[t]) t++;
        tau = t; break;
      }
    }
    if (tau < 0) {
      // nothing cleared the bar: fall back to the deepest dip, and let its low clarity say "unsure"
      let best = tauMin;
      for (let t = tauMin + 1; t < tauMax; t++) if (dp[t] < dp[best]) best = t;
      tau = best;
    }
    if (tau <= tauMin || tau >= tauMax) return null;    // a dip at the edge of the range isn't a real pitch

    // Step 3b, the octave check (added after testing real recordings). As a plucked string rings,
    // its fundamental fades faster than its 2nd harmonic, so the wave comes to ALMOST repeat every
    // half period and step 3 lands an octave too high. A true period shows an even better match
    // at double the lag; a real note's double lag is only ever about as good, never much better.
    // Dips are compared at their parabola-refined bottoms (step 4's trick): at high notes a period of
    // 33.4 samples looks worse at 33 than its double does at 67, just from where the samples fall.
    const refine = t => {
      const a = dp[t - 1], b = dp[t], c = dp[t + 1], den = a - 2 * b + c;
      if (!(den > 0)) return {at: t, depth: b};
      const s = Math.max(-0.5, Math.min(0.5, (a - c) / (2 * den)));
      return {at: t + s, depth: Math.max(0, b - (a - c) * s / 4)};
    };
    // The same test for a period three times as long (the "twelfth" error: a low A whose fundamental
    // and 2nd harmonic are faint reads as the E above, its 3rd harmonic). For k = 3 the lower note's
    // tell-tale harmonics sit at 1/3, 2/3, 4/3 and 5/3 of the higher reading.
    for (let guard = 0; guard < 3; guard++) {
      let moved = false;
      for (const k of o.subharmonics) {
        const tk = tau * k;
        if (tk + 2 >= tauMax) continue;
        let bk = tk;
        for (let t = tk - 2; t <= tk + 2; t++) if (dp[t] < dp[bk]) bk = t;   // the dip may sit a sample off
        const one = refine(tau), lower = refine(bk);
        // only second-guess a so-so match: when the first dip is already near-perfect (clean high
        // notes), both numbers are tiny and their ratio is just noise
        if (!(one.depth > o.octaveFloor && lower.depth < one.depth * o.octaveRatio)) continue;
        // Last word goes to the spectrum: if the note really is lower, there must be actual sound at its
        // harmonics that aren't also harmonics of the higher reading (for an octave: ½, 1½, 2½ of it).
        // If there's next to nothing there, the lower note is a phantom of the maths. (Measured on the
        // recordings: every wrong halving had under 0.3% of such energy; nearly all right ones had more.)
        const fh = sampleRate / one.at;
        let odd = 0;
        for (let j = 1; j < 3 * k; j++) if (j % k) odd += power(buf, sampleRate, fh * j / k);
        const even = power(buf, sampleRate, fh) + power(buf, sampleRate, fh * 2);
        if (odd > even * o.octaveEnergy * (k === 2 ? 1 : o.twelfthEnergy)) { tau = bk; moved = true; break; }
      }
      if (!moved) break;
    }

    // Step 4: parabola through (tau-1, tau, tau+1); its vertex is the refined period
    const a = dp[tau - 1], b = dp[tau], c = dp[tau + 1], den = a - 2 * b + c;
    const shift = den > 0 ? (a - c) / (2 * den) : 0;    // always within ±0.5 of a sample
    const period = tau + Math.max(-0.5, Math.min(0.5, shift));
    const freq = sampleRate / period;
    if (freq < o.minFreq || freq > o.maxFreq) return null;
    return {freq, clarity: Math.max(0, Math.min(1, 1 - b))};
  }

  /* The Goertzel algorithm: how much of ONE frequency is in a block of sound. It's a single bin of a
     Fourier transform (FFT), so it's far cheaper than a whole FFT when you only need to ask about a
     few frequencies. The Hann window fades the block's edges so the cut-off ends don't smear energy. */
  function power(buf, sampleRate, f) {
    const N = buf.length, c = 2 * Math.cos(2 * Math.PI * f / sampleRate);
    let s1 = 0, s2 = 0;
    for (let i = 0; i < N; i++) {
      const s = buf[i] * (0.5 - 0.5 * Math.cos(2 * Math.PI * i / (N - 1))) + c * s1 - s2;
      s2 = s1; s1 = s;
    }
    return s1 * s1 + s2 * s2 - c * s1 * s2;
  }

  /* ------------------------------------------------------------------ frequency -> note
     MIDI numbers count semitones (frets): A4 = 440 Hz = 69, and each semitone up multiplies the
     frequency by 2^(1/12). So the semitone count is 12 · log2(f / 440) above 69. Rounding gives the
     nearest note; what's left over, times 100, is the cents (a semitone = 100 cents). */
  function noteOf(freq, a4 = DEFAULTS.a4) {
    const exact = 69 + 12 * Math.log2(freq / a4);
    const midi = Math.round(exact);
    const pitchClass = ((midi % 12) + 12) % 12;          // 0 = C ... 11 = B, octave thrown away
    return {
      midi, pitchClass, name: NAMES[pitchClass],
      octave: Math.floor(midi / 12) - 1,                 // MIDI 60 = C4 (middle C), so octave = midi/12 - 1
      cents: (exact - midi) * 100,                       // -50 .. +50
      freq,
    };
  }

  /* RMS (root mean square): square every sample, average, square-root. A fair "how loud" that
     doesn't cancel out just because a wave swings both above and below zero. */
  function rmsOf(buf) {
    let s = 0;
    for (let i = 0; i < buf.length; i++) s += buf[i] * buf[i];
    return Math.sqrt(s / buf.length);
  }

  const median = xs => { const s = [...xs].sort((p, q) => p - q), m = s.length >> 1; return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2; };

  /* ------------------------------------------------------------------ the tracker
     Turns a jittery stream of per-frame guesses into (a) one steady "current note" for the display
     and (b) a clean history of note EVENTS for Phase 2's key finder.
     It never touches the mic, so tests can feed it fake frames with fake timestamps.

     A history event looks like:
       { id, midi, pitchClass, name, octave, freq, cents, confidence, startedAt, durationMs, ended }
     durationMs matters: the Krumhansl key method weighs each pitch by how long it sounded. */
  function createTracker(opts = {}) {
    const o = {...DEFAULTS, ...opts};
    let candidate = null, candidateCount = 0;    // the note we're auditioning before showing it
    let current = null;                          // the note being shown (null = nothing confident)
    let lastGood = 0;                            // time of the last confident frame for `current`
    let recent = [];                             // the last few frequencies of `current`, for a median
    let event = null;                            // the history event being held right now
    let nextId = 1, lastOnset = -1e9, onsetUsed = -1e9, repluck = null;   // repluck: a same-pitch pluck being confirmed
    let votes = {};                              // frames heard per octave of the current note
    const history = [];
    const listeners = {note: [], noteend: []};
    const emit = (k, v) => listeners[k].forEach(f => f(v));

    function closeEvent(now) {
      if (!event) return;
      event.durationMs = Math.max(0, now - event.startedAt);   // `now` is the last frame that really heard it
      event.ended = true;
      const ev = event; event = null;
      if (ev.durationMs < o.minNoteMs) {         // a blip: forget it was ever logged
        const i = history.indexOf(ev); if (i >= 0) history.splice(i, 1);
        return;
      }
      emit('noteend', ev);
    }
    function openEvent(n, now, confidence) {
      closeEvent(now);
      event = {id: nextId++, midi: n.midi, pitchClass: n.pitchClass, name: n.name, octave: n.octave,
        freq: n.freq, cents: n.cents, confidence, startedAt: now, durationMs: 0, ended: false};
      history.push(event);
      while (history.length > o.historySize) history.shift();
      emit('note', event);
    }

    /* Feed one analysis frame.  det = yin()'s result or null; rms = loudness; gated = too quiet;
       onset = the onset detector heard a fresh pluck this frame. Returns what to show right now. */
    function push(det, rms, now, gated, onset = false) {
      const ok = !gated && det && det.clarity >= o.minClarity;
      const n = ok ? noteOf(det.freq, o.a4) : null;
      // a pluck heard recently (the pitch can take a frame or two to come clear after it)
      if (onset) lastOnset = now;
      const attack = now - lastOnset < o.onsetHoldMs;

      if (n) {
        // A string can't leap a whole octave on its own. An exact octave (or two) away from the
        // ringing note, with no fresh pluck, is the detector slipping on a harmonic: same note.
        // Which octave it IS gets decided by majority over the note's life, not by its first few
        // frames (the pick's attack is the noisiest moment, and it once locked F♯4 in as F♯3).
        if (current && n.midi !== current.midi && (n.midi - current.midi) % 12 === 0 && !attack) {
          lastGood = now; candidate = null; candidateCount = 0;
          votes[n.midi] = (votes[n.midi] || 0) + 1;
          if (votes[n.midi] > (votes[current.midi] || 0)) {        // the other octave has won: relabel
            current = n; recent = [det.freq];
            if (event) Object.assign(event, {midi: n.midi, name: n.name, octave: n.octave, freq: n.freq, cents: n.cents});
          } else {
            if (event) event.durationMs = now - event.startedAt;
            return {note: noteOf(median(recent), o.a4), confidence: det.clarity};
          }
        }
        if (current && n.midi === current.midi) {
          votes[n.midi] = (votes[n.midi] || 0) + 1;
          lastGood = now; candidate = null; candidateCount = 0;
          recent.push(det.freq); if (recent.length > 7) recent.shift();
          // Re-plucking the same note: same pitch, but a fresh onset starts a new event (A, A = two
          // notes). Only once the pitch has STAYED the same for holdFrames after the pluck, though: when
          // you move to a new note, the window still holds the old one for a frame or two.
          if (attack && lastOnset > onsetUsed && event && lastOnset - event.startedAt > o.minRepeatMs) {
            if (!repluck || repluck.at !== lastOnset) repluck = {at: lastOnset, count: 0};
            if (++repluck.count >= o.holdFrames) { onsetUsed = lastOnset; repluck = null; openEvent(current, lastOnset, det.clarity); }
          }
        } else {
          // a different note: it has to show up `holdFrames` times in a row before we switch to it
          repluck = null;
          if (candidate && candidate.midi === n.midi) candidateCount++;
          else { candidate = n; candidateCount = 1; }
          if (candidateCount >= o.holdFrames) {
            current = n; recent = [det.freq]; lastGood = now; candidate = null; candidateCount = 0;
            votes = {[n.midi]: o.holdFrames}; repluck = null;
            if (attack) onsetUsed = lastOnset;               // this pluck is spent on this note
            openEvent(n, now, det.clarity);
          }
        }
      }
      // nothing confident for long enough: the note has ended
      if (current && now - lastGood > o.releaseMs) {
        closeEvent(lastGood);
        current = null; recent = [];
      }

      if (!current) return {note: null, confidence: ok ? det.clarity : (det ? det.clarity : 0)};
      // the display uses the median of recent frames: one bad frame can't yank the needle
      const shown = noteOf(median(recent), o.a4);
      // only frames that actually hear the note lengthen it: the release wait isn't playing time
      if (event && ok && n.midi === event.midi) {
        event.durationMs = now - event.startedAt;
        event.freq = shown.freq; event.cents = shown.cents;     // a running best estimate of its pitch
        event.confidence = Math.max(event.confidence, det.clarity);
      }
      return {note: shown, confidence: ok ? det.clarity : 0};
    }

    return {
      push,
      setA4(a4) { o.a4 = a4; },                 // the reference pitch notes are named against (see adaptTuning)
      flush(now) { closeEvent(now); current = null; candidate = null; recent = []; },
      on(k, f) { listeners[k].push(f); return () => { listeners[k] = listeners[k].filter(g => g !== f); }; },
      get history() { return history.map(e => ({...e})); },   // copies, so nobody edits ours by accident
      clear() { history.length = 0; event = null; },
    };
  }

  /* ------------------------------------------------------------------ one frame at a time
     createAnalyzer does everything that happens to one block of samples: noise gate, onset detector,
     YIN, tracker. The live mic loop and the tests both feed it, so the tests measure the live code.
     process(buf, now): buf = the newest samples (the AnalyserNode's 4096), now = time in ms. */
  function createAnalyzer(sampleRate, opts = {}) {
    const o = {...DEFAULTS, ...opts};
    const tracker = createTracker(o);
    const tail = Math.round(sampleRate * 0.016);       // ~16 ms: about one frame's worth of new sound
    let startedAt = null, noiseFloor = Infinity, tails = [];

    /* Noise gate. For the first ~0.6 s we measure the room: the QUIETEST moment, not the average, so
       pressing Start mid-strum doesn't teach it that the guitar is background noise (capped too).
       Then the gate is 3x that level, never below an absolute floor, and keeps re-learning slowly
       while it's quiet so a noisier room doesn't make it fire on the fridge. */
    const CALIBRATE_MS = 600, MAX_FLOOR = 0.01;
    function gateFor(rms, now) {
      if (startedAt == null) startedAt = now;
      if (now - startedAt < CALIBRATE_MS) { noiseFloor = Math.min(noiseFloor, rms, MAX_FLOOR); return Infinity; }
      if (!isFinite(noiseFloor)) noiseFloor = 0;
      const gate = Math.max(o.absGate, noiseFloor * o.gateRatio);
      if (rms < gate) noiseFloor = Math.min(MAX_FLOOR, noiseFloor * 0.995 + rms * 0.005);
      return gate;
    }

    /* Onset detector. A pick or finger hitting a string is a sudden burst of energy. Each frame we
       measure only the newest ~16 ms (the rest of the buffer is old news) and flag an onset when it's
       onsetRatio times louder than the quietest of the last few frames, and still rising. This catches
       a re-plucked note, which pitch alone can't (A then A has no pitch change). */
    function onsetIn(buf, gate) {
      let e = 0; for (let i = buf.length - tail; i < buf.length; i++) e += buf[i] * buf[i];
      e /= tail;
      const before = tails.length >= 3 ? Math.min(...tails.slice(-3)) : Infinity, prev = tails[tails.length - 1];
      tails.push(e); if (tails.length > 6) tails.shift();
      return isFinite(gate) && Math.sqrt(e) > gate && e > before * o.onsetRatio && e > prev * 1.2;
    }

    /* The guitar's own tuning. Amateur guitars are often a little sharp or flat all over, and a note 25
       cents flat sits halfway to the next one down, so vibrato tips it into the wrong name (GuitarSet
       detuned 25 cents: notes found fell from 79% to 42%). So we keep a running average of how far
       steady, confident notes sit from A = 440, and name notes against that. Cents wrap round (+49 and
       −49 are neighbours), so the average is circular: each offset is a point on a circle, and the
       direction of their mean is the offset. Applied once there's enough evidence and it's more than
       10 cents off. The offset is reported, so a page can say "your guitar is about 25 cents flat". */
    let tx = 0, ty = 0, tN = 0, tuning = 0;
    function learnTuning(det) {
      const c = 1200 * Math.log2(det.freq / 440), a = 2 * Math.PI * c / 100;
      tx = tx * 0.98 + Math.cos(a) * 0.02; ty = ty * 0.98 + Math.sin(a) * 0.02; tN++;
      const r = Math.hypot(tx, ty) / (1 - Math.pow(0.98, tN)), off = Math.atan2(ty, tx) * 100 / (2 * Math.PI);
      tuning = tN >= 40 && r > 0.6 && Math.abs(off) >= 10 ? off : (Math.abs(off) < 6 ? 0 : tuning);
      tracker.setA4(440 * Math.pow(2, tuning / 1200));
    }

    function process(buf, now) {
      const win = buf.length > o.windowSize ? buf.subarray(buf.length - o.windowSize) : buf;
      const rms = rmsOf(win), gate = gateFor(rms, now), gated = rms < gate;
      const onset = onsetIn(buf, gate);
      const det = gated ? null : yin(win, sampleRate, o);         // skip the maths when it's quiet
      if (o.adaptTuning && det && det.clarity >= 0.9) learnTuning(det);
      const view = tracker.push(det, rms, now, gated, onset);
      return {...view, rms, onset, gate: isFinite(gate) ? gate : null, calibrating: !isFinite(gate), raw: det, sampleRate,
        tuning, a4: 440 * Math.pow(2, tuning / 1200)};
    }
    return {process, tracker, flush: now => tracker.flush(now)};
  }

  /* ------------------------------------------------------------------ the microphone
     Signal path:  mic -> high-pass 60 Hz -> low-pass 2.2 kHz -> AnalyserNode
     The high-pass removes rumble (desk bumps, AC hum's lowest part) below the guitar's range; the
     low-pass trims the bright upper harmonics that make the wave messier without changing its pitch.
     The AnalyserNode is a tap: every animation frame (~60 a second) we copy out its newest 4096
     samples and hand them to createAnalyzer (which uses the newest 2048 for pitch). */
  function create(opts = {}) {
    const o = {...DEFAULTS, ...opts};
    const listeners = {frame: [], state: [], note: [], noteend: [], raw: []};
    const emit = (k, v) => listeners[k].forEach(f => f(v));
    let ctx = null, stream = null, nodes = [], raf = 0, buf = null, analyser = null, an = null, rawAnalyser = null, rawBuf = null;
    let state = 'idle', kept = [];                      // kept: finished notes, carried across Stop/Start

    const setState = (s, detail) => { state = s; emit('state', {state: s, detail}); };

    function loop() {
      analyser.getFloatTimeDomainData(buf);
      const view = an.process(buf, performance.now());
      emit('frame', view);
      // the raw samples, for other listeners (the chord finder needs the full 8192)
      // the full, unfiltered sound for chords (the filters that help pitch would cut the bass notes)
      if (rawAnalyser && listeners.raw.length) { rawAnalyser.getFloatTimeDomainData(rawBuf); emit('raw', {buf: rawBuf, sampleRate: ctx.sampleRate, view}); }
      raf = requestAnimationFrame(loop);
    }

    async function start() {
      if (state === 'listening' || state === 'starting') return;
      // Browsers only expose the mic on https:// or http://localhost. Elsewhere this is undefined.
      if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) { setState('insecure'); return; }
      setState('starting');
      try {
        // Make (or wake) the AudioContext inside the button tap: Safari refuses audio otherwise.
        const AC = window.AudioContext || window.webkitAudioContext;
        // a host page (the book) can lend its own AudioContext; otherwise make one
        ctx = ctx || (o.context ? o.context() : new AC());
        // iOS: while listening, the audio session must allow recording as well as playing
        try { if (navigator.audioSession) navigator.audioSession.type = 'play-and-record'; } catch (e) {}
        const resumed = ctx.resume();                   // don't await yet: iOS wants this in the same tap
        // Voice-call clean-up (echo cancelling, noise suppression, auto volume) mangles an
        // instrument, so ask for the raw signal.
        stream = await navigator.mediaDevices.getUserMedia({audio: {echoCancellation: false, noiseSuppression: false, autoGainControl: false}});
        await resumed;
        const src = ctx.createMediaStreamSource(stream);
        const hp = ctx.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = o.highpass; hp.Q.value = 0.707;
        const lp = ctx.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = o.lowpass; lp.Q.value = 0.707;
        analyser = ctx.createAnalyser(); analyser.fftSize = o.bufferSize; analyser.smoothingTimeConstant = 0;
        src.connect(hp); hp.connect(lp); lp.connect(analyser);   // not connected to the speakers: no feedback
        nodes = [src, hp, lp, analyser];
        buf = new Float32Array(analyser.fftSize);
        if (o.rawSize) {                                // a second tap, before the filters (for chords)
          rawAnalyser = ctx.createAnalyser(); rawAnalyser.fftSize = o.rawSize; rawAnalyser.smoothingTimeConstant = 0;
          src.connect(rawAnalyser); nodes.push(rawAnalyser); rawBuf = new Float32Array(o.rawSize);
        }
        an = createAnalyzer(ctx.sampleRate, o);          // fresh gate calibration each Start
        an.tracker.on('note', e => emit('note', e));
        an.tracker.on('noteend', e => { kept.push(e); while (kept.length > o.historySize) kept.shift(); emit('noteend', e); });
        setState('listening');
        loop();
      } catch (e) {
        teardown();
        const name = e && e.name;
        setState(name === 'NotAllowedError' || name === 'SecurityError' ? 'denied' : name === 'NotFoundError' || name === 'OverconstrainedError' ? 'nomic' : 'error', e && e.message);
      }
    }

    function teardown() {
      cancelAnimationFrame(raf); raf = 0;
      nodes.forEach(n => { try { n.disconnect(); } catch (e) {} }); nodes = [];
      if (stream) stream.getTracks().forEach(t => t.stop());   // turns the browser's mic light off
      stream = null; analyser = null; rawAnalyser = null;
    }
    function stop() {
      teardown();
      if (an) an.flush(performance.now());
      // never pause a borrowed context: the host's own sounds run on it
      if (ctx && ctx.state === 'running' && !o.context) ctx.suspend();
      try { if (navigator.audioSession) navigator.audioSession.type = 'playback'; } catch (e) {}
      setState('idle');
    }

    // iOS suspends audio when the tab goes to the background; wake it when we come back.
    document.addEventListener('visibilitychange', () => {
      if (!document.hidden && state === 'listening' && ctx && ctx.state !== 'running') ctx.resume();
    });

    return {
      start, stop,
      get state() { return state; },
      // finished notes (from every Start/Stop) plus the one ringing now, oldest first
      get history() {
        const live = an ? an.tracker.history.filter(e => !e.ended) : [];
        return [...kept.map(e => ({...e})), ...live].slice(-o.historySize);
      },
      clearHistory: () => { kept = []; if (an) an.tracker.clear(); },
      on(k, f) { listeners[k].push(f); return () => { listeners[k] = listeners[k].filter(g => g !== f); }; },
    };
  }

  return {yin, noteOf, rmsOf, power, createTracker, createAnalyzer, create, NAMES, DEFAULTS};
})();
if (typeof module !== 'undefined') module.exports = PitchEngine;   // lets Node tests require() it

/* Song Compass — chord finder (Phase 4).
   Audio maths only (no DOM). One global, ChordFinder, like PitchEngine and KeyFinder.

   How it hears a chord:
     1. FFT. A Fourier transform splits a block of sound into the frequencies inside it, like a prism
        splitting light. We use 8192 samples (~0.17 s): enough detail to tell low E (82 Hz) from F (87 Hz).
     2. Chromagram. Every frequency peak belongs to a note; fold all octaves together into 12 bins
        (C, C♯ … B). A strummed C chord lights up C, E and G. A separate "bass" chromagram keeps only
        the low notes, because the lowest note usually names the chord.
     3. Templates. Compare the 12 bins with every chord's pattern (12 roots × 16 qualities, from the
        book's own chord list) and take the best match. Each template includes the overtones a real
        string adds (a C string also sounds a faint G and E above it), so they don't fool it. */
const ChordFinder = (() => {
  'use strict';
  // The trained network (chord-net.js), when it's loaded: in the book it's spliced in just before this file;
  // in Node it sits next to this file. Without it the finder still works, on templates alone.
  const DEFAULT_NET = typeof ChordNet !== 'undefined' ? ChordNet
    : (typeof require === 'function' ? (() => { try { return require('./chord-net.js'); } catch (e) { return null; } })() : null);
  // the second, streaming network (chord-net2.js, a GRU): votes alongside, and supplies the notes (see createNoteTracker)
  const DEFAULT_NET2 = typeof ChordNet2 !== 'undefined' ? ChordNet2
    : (typeof require === 'function' ? (() => { try { return require('./chord-net2.js'); } catch (e) { return null; } })() : null);

  const SH = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];
  // Chord qualities and their notes (semitones above the root): the book's own list (app_data.json
  // qualIv; test-chords.js asserts these match).
  const QUALITIES = {
    '': [0, 4, 7], 'm': [0, 3, 7], '7': [0, 4, 7, 10], 'm7': [0, 3, 7, 10], 'maj7': [0, 4, 7, 11],
    'm7♭5': [0, 3, 6, 10], '°': [0, 3, 6], 'sus2': [0, 2, 7], 'sus4': [0, 5, 7], 'add9': [0, 2, 4, 7],
    '7♭9': [0, 1, 4, 7, 10], '5': [0, 7], '6': [0, 4, 7, 9], 'm6': [0, 3, 7, 9], '9': [0, 2, 4, 7, 10],
    'm9': [0, 2, 3, 7, 10],
  };

  const DEFAULTS = {
    fftSize: 8192,
    a4: 440,                      // reference pitch; the page passes the pitch engine's learned tuning
    minFreq: 65, maxFreq: 2100,   // a little below low E, a little above the top of the neck
    bassMax: 260,                 // notes below this count as "bass" (low E–A–D strings, open/low frets)
    harmonicDecay: 0.6,           // how fast a string's overtones fade, for the templates
    learnedBlend: 0.3,            // 0..1: how much of the learned (real-guitar) template to mix in (validated on
                                  // held-out GuitarSet players and on IDMT: 0.3 gains everywhere, 0.5+ costs clean chords)
    compress: 0.33,               // peak strength = magnitude^compress (cube root; 0.5 and 1 scored worse)
    settleMs: 130,                // time to ignore right after a strum (the pick noise). In ms, not frames: the
                                  // live page runs ~60 frames a second, the tests 30, and both must match
    switchMargin: 0.03,           // a new chord must beat the one on screen by this much
    bassWeight: 0.05,             // bonus when the bass note is the chord's root (0.15 / 0.3 scored worse)
    complexity: 0,                // penalty per note beyond three (0.012 / 0.03 scored worse)
    qualities: null,              // limit the vocabulary (array of quality keys), or null for all 16
    // Rare chords must earn their name. On real strummed guitars the third is quiet (low strings dominate),
    // so without this a plain major chord read as a power chord 30% of the time (GuitarSet, 27 Oct 2026).
    prior: {'5': -0.1, 'sus2': -0.05, 'sus4': -0.05},
    attribute: false,             // subtract each note's overtones from the peaks above it (see chroma)
    attrDecay: 0.5,               // assumed overtone strength per harmonic step, for attribution
    keyBonus: 0.06,               // with a key set (tracker.setKey): bonus for chords whose notes are all in it
    net: DEFAULT_NET,             // the trained network (ChordNet), if loaded: an extra vote per chord
    netWeight: 0.5,               // how much its vote counts (its probability for the chord's root × family); swept 0.1–3
    net2: DEFAULT_NET2,           // the second network voting alongside (the streaming GRU next to the MLP)
    net2Weight: 0.25,             // its weight (swept 0.25 / 0.5 with the MLP at 0.5)
    adaptTuning: true,            // tracker learns the guitar's tuning from the chord spectra (see tracker.a4)
    segmentWeight: 1,             // judge the chord on everything since it began too, not just this strum
    segmentDecay: 0.97,           // per frame, how fast that long memory fades
  };

  /* ---------------------------------------------------------------- FFT
     The classic radix-2 Cooley–Tukey FFT: split the block into even and odd samples, transform each
     half, and combine; repeat down to single samples. N·log2(N) steps instead of N². */
  function fft(re, im) {
    const n = re.length;
    for (let i = 1, j = 0; i < n; i++) {                     // bit-reversal reordering
      let bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit;
      if (i < j) { [re[i], re[j]] = [re[j], re[i]]; [im[i], im[j]] = [im[j], im[i]]; }
    }
    for (let len = 2; len <= n; len <<= 1) {
      const ang = -2 * Math.PI / len, wr = Math.cos(ang), wi = Math.sin(ang);
      for (let i = 0; i < n; i += len) {
        let cr = 1, ci = 0;
        for (let k = 0; k < len / 2; k++) {
          const a = i + k, b = a + len / 2, tr = re[b] * cr - im[b] * ci, ti = re[b] * ci + im[b] * cr;
          re[b] = re[a] - tr; im[b] = im[a] - ti; re[a] += tr; im[a] += ti;
          const nr = cr * wr - ci * wi; ci = cr * wi + ci * wr; cr = nr;
        }
      }
    }
  }
  const hannCache = {};
  const hann = n => hannCache[n] || (hannCache[n] = Float32Array.from({length: n}, (_, i) => 0.5 - 0.5 * Math.cos(2 * Math.PI * i / (n - 1))));

  /* ---------------------------------------------------------------- the chromagram
     Only spectral PEAKS count (a bin louder than both neighbours and well above the average): the
     notes, not the smear between them. Each peak's frequency is refined between bins (a parabola
     through the peak, as YIN does), turned into a note, and its strength added to that note's bin.
     Strength is the square root of the magnitude ("compressed"), so one loud string can't drown the
     others: a chord is about which notes are there, not which is loudest. */
  function chroma(buf, sampleRate, opts = {}) {
    const o = {...DEFAULTS, ...opts}, N = o.fftSize;
    const x = buf.length > N ? buf.subarray(buf.length - N) : buf, w = hann(N);
    const re = new Float32Array(N), im = new Float32Array(N);
    for (let i = 0; i < x.length; i++) re[i] = x[i] * w[i];
    fft(re, im);
    const half = N / 2, mag = new Float32Array(half);
    for (let k = 0; k < half; k++) mag[k] = Math.hypot(re[k], im[k]);
    // the network's input (nn/features.py computes the same 61 numbers): per semitone C2..B6 the loudest
    // magnitude in its band, log-compressed, the frame's loudest bin at 0, all in [-1, 0]; then log loudness
    const spec = new Float32Array(61); let mx = -Infinity;
    for (let m = 36; m <= 95; m++) {
      const flo = 440 * Math.pow(2, (m - 0.5 - 69) / 12), fhi = 440 * Math.pow(2, (m + 0.5 - 69) / 12);
      const klo = Math.ceil(flo * N / sampleRate); let khi = Math.floor(fhi * N / sampleRate); if (khi < klo) khi = klo;
      let best = 0; for (let k = klo; k <= khi; k++) if (mag[k] > best) best = mag[k];
      const v = Math.log(best + 1e-6); spec[m - 36] = v; if (v > mx) mx = v;
    }
    for (let i = 0; i < 60; i++) spec[i] = Math.max(-9, Math.min(0, spec[i] - mx)) / 9;
    { let e = 0; for (let i = 0; i < x.length; i++) e += x[i] * x[i]; spec[60] = Math.max(-5, Math.min(0, Math.log10(Math.sqrt(e / x.length) + 1e-6))) / 5; }
    const kLo = Math.max(2, Math.floor(o.minFreq * N / sampleRate)), kHi = Math.min(half - 2, Math.ceil(o.maxFreq * N / sampleRate));
    let mean = 0; for (let k = kLo; k <= kHi; k++) mean += mag[k]; mean /= (kHi - kLo + 1);

    const c = new Float64Array(12), bass = new Float64Array(12);
    let bassLow = Infinity, bassPc = -1, energy = 0;
    const peaks = []; let tcx = 0, tcy = 0;
    for (let k = kLo; k <= kHi; k++) {
      const m = mag[k];
      if (!(m > mag[k - 1] && m >= mag[k + 1] && m > mean * 4)) continue;
      const a = Math.log(mag[k - 1] + 1e-12), b = Math.log(m + 1e-12), g = Math.log(mag[k + 1] + 1e-12);
      const shift = (a - g) / (2 * (a - 2 * b + g) || 1);    // between-bin refinement (on log magnitude)
      const f = (k + Math.max(-0.5, Math.min(0.5, shift))) * sampleRate / N;
      const midi = 69 + 12 * Math.log2(f / o.a4), near = Math.round(midi);   // a4: the guitar's own tuning, if learned
      // tuning evidence, from every strong peak (before the in-tune check below): each peak's offset
      // from the nearest note, as a point on a circle so +49 and −49 cents count as neighbours
      if (m > mean * 8) { const a = 2 * Math.PI * (midi - near), wt = Math.sqrt(m); tcx += Math.cos(a) * wt; tcy += Math.sin(a) * wt; }
      if (Math.abs(midi - near) > 0.35) continue;               // far between two notes: not a note
      peaks.push({f, m, pc: ((near % 12) + 12) % 12});
    }
    /* Harmonic attribution (o.attribute): walk the peaks from the bottom up. A peak sitting on a whole-
       number multiple (2nd–8th harmonic) of a lower note already heard is partly that note's overtone:
       take away the share the overtone would explain (attrDecay per harmonic step) and keep the rest.
       What's left is what was really played, so a quiet played third isn't mistaken for an echo, and a
       loud echo isn't mistaken for a played note. */
    const heard = [];
    for (const p of peaks) {
      let w = p.m;
      if (o.attribute) for (const q of heard) {
        const r = p.f / q.f, hN = Math.round(r);
        if (hN >= 2 && hN <= 8 && Math.abs(r - hN) < 0.03 * hN) w -= q.m * Math.pow(o.attrDecay, hN - 1);
      }
      if (w <= p.m * 0.1) continue;                             // all (or nearly all) echo
      heard.push({f: p.f, m: w});
      const s = Math.pow(w, o.compress);
      c[p.pc] += s; energy += w * w;
      if (p.f < o.bassMax) { bass[p.pc] += s; if (p.f < bassLow && p.m > mean * 8) { bassLow = p.f; bassPc = p.pc; } }
    }
    // cents: how far the strong peaks sit from o.a4's notes (circular mean); tuneWeight: how much evidence
    return {chroma: Array.from(c), bass: Array.from(bass), bassPc, energy, spec,
      cents: Math.atan2(tcy, tcx) * 100 / (2 * Math.PI), tuneWeight: Math.hypot(tcx, tcy)};
  }

  /* ---------------------------------------------------------------- templates
     A chord's expected chromagram: each chord tone, plus the overtones a real string adds. The 3rd
     overtone of a note sounds a fifth above it (C → G), the 5th a major third above (C → E); the 2nd
     and 4th are the same note an octave up. Each overtone is fainter (harmonicDecay per step). */
/* LEARNED:BEGIN */
  // GENERATED by learn-templates.js from GuitarSet players 00, 01, 02 (CC BY 4.0). Do not edit.
  // Per quality: the average 12-bin chroma of real guitars playing it, root at index 0.
  const LEARNED = {"5":[0.763,0.0692,0.1172,0.0407,0.0802,0.0696,0.0802,0.6028,0.0524,0.0518,0.0588,0.0879],"6":[0.7408,0.1643,0.0555,0.0335,0.4121,0.1239,0.0711,0.3544,0.1026,0.2352,0.077,0.1799],"7":[0.5222,0.0776,0.139,0.1238,0.4052,0.1697,0.1338,0.5256,0.1036,0.1375,0.3762,0.1682],"sus2":[0.5752,0.119,0.2482,0.0998,0.1478,0.0931,0.09,0.678,0.1795,0.0866,0.0364,0.2099],"maj7":[0.4469,0.1108,0.2038,0.1376,0.5041,0.1058,0.1582,0.4973,0.0472,0.0621,0.0374,0.4271],"":[0.671,0.0755,0.1232,0.0509,0.3972,0.0682,0.0754,0.5717,0.0729,0.0536,0.0533,0.1425],"m7":[0.6035,0.0707,0.1255,0.3565,0.0617,0.0832,0.0478,0.4917,0.064,0.0552,0.4661,0.0936],"m7♭5":[0.6416,0.1831,0.0677,0.3654,0.1348,0.0862,0.369,0.1883,0.0298,0.1055,0.4439,0.1024],"m":[0.6968,0.0858,0.1359,0.3245,0.0846,0.0566,0.077,0.5909,0.0689,0.0385,0.0814,0.071],"sus4":[0.6631,0.2387,0.0847,0.0637,0.1546,0.1277,0.1346,0.5468,0.2909,0.1046,0.1374,0.1425]};
  /* LEARNED:END */
  const templateCache = {};
  /* A template is the hand-built one (notes + idealised overtones), blended with the one learned from real
     guitars (LEARNED, where there's enough data for that quality): blend 0 = physics only, 1 = learned only. */
  function templatesFor(decay, blend = 0) {
    const key = decay + ':' + blend;
    if (templateCache[key]) return templateCache[key];
    const out = [];
    for (const [q, iv] of Object.entries(QUALITIES)) for (let root = 0; root < 12; root++) {
      const t = new Float64Array(12);
      for (const x of iv) {
        const pc = (root + x) % 12;
        // harmonics 1..6: same, same, +7, same, +4, +7 (in pitch-class terms)
        [0, 0, 7, 0, 4, 7].forEach((add, h) => t[(pc + add) % 12] += Math.pow(decay, h));
      }
      const norm = Math.hypot(...t), L = LEARNED[q];
      const mixed = Array.from(t, (v, i) => (1 - (L ? blend : 0)) * v / norm + (L ? blend * L[(i - root + 12) % 12] : 0));
      const n2 = Math.hypot(...mixed);
      out.push({root, quality: q, name: SH[root] + q, notes: iv.map(x => (root + x) % 12), t: mixed.map(v => v / n2)});
    }
    return (templateCache[key] = out);
  }
  const TEMPLATES = templatesFor(DEFAULTS.harmonicDecay, DEFAULTS.learnedBlend);

  /* Rank every chord for one chromagram. score = cosine similarity (how closely the two 12-bin
     patterns line up, 0..1) + a bonus when the bass note is the root − a small penalty for extra
     notes. */
  function match(ch, opts = {}) {
    const o = {...DEFAULTS, ...opts};
    const norm = Math.hypot(...ch.chroma);
    if (!(norm > 0)) return [];
    const v = ch.chroma.map(x => x / norm);
    const bassTotal = ch.bass.reduce((a, b) => a + b, 0);
    // the key prior: in E♭ major, E♭ A♭ B♭ Cm Fm Gm are far likelier than E or B (a minor key also
    // allows its raised seventh, for the major V)
    let keyPcs = null;
    if (o.key && o.keyBonus) {
      const st = o.key.mode === 'minor' ? [0, 2, 3, 5, 7, 8, 10, 11] : [0, 2, 4, 5, 7, 9, 11];
      keyPcs = new Set(st.map(x => (o.key.tonic + x) % 12));
    }
    return templatesFor(o.harmonicDecay, o.learnedBlend).filter(T => !o.qualities || o.qualities.includes(T.quality)).map(T => {
      let cos = 0; for (let i = 0; i < 12; i++) cos += v[i] * T.t[i];
      const bassRoot = ch.bassPc === T.root ? 1 : bassTotal > 0 ? ch.bass[T.root] / bassTotal * 0.5 : 0;
      return {root: T.root, quality: T.quality, name: T.name, notes: T.notes,
        score: cos + o.bassWeight * bassRoot - o.complexity * Math.max(0, T.notes.length - 3) + (o.prior[T.quality] || 0)
          + (keyPcs && T.notes.every(pc => keyPcs.has(pc)) ? o.keyBonus : 0)};
    }).sort((a, b) => b.score - a.score);
  }

  /* ---------------------------------------------------------------- the chord tracker
     Turns frame-by-frame guesses into chord EVENTS, like the note tracker: chromagrams are averaged
     over the current strum (reset on each new strum, so the old chord's ring doesn't blur the new one),
     a new chord must win holdFrames times running, and each event records how long it lasted.
     Feed it: push(chromaResult, timeMs, onset, gated). */
  function createTracker(opts = {}) {
    const o = {holdMs: 30, releaseMs: 400, minChordMs: 150, historySize: 16, ...DEFAULTS, ...opts};
    let acc = null, accN = 0, current = null, candidate = null, candidateAt = 0, lastGood = 0, event = null, nextId = 1, onsetAt = -1e9;
    let seg = null;                              // everything heard since the current chord began (fading)
    // the network: recent frames (for its context window) and its averaged probabilities over the strum
    const recentSpec = [];                       // [{t, spec}], newest last (for a stateless net's context window)
    let netAcc = null, netN = 0, lastNet = null;
    // one runner per network: a streaming net (train2.py) keeps its own state and takes a frame every ~HOP_MS;
    // a stateless net (train.py) is fed its context window from recentSpec
    function runner(NET) {
      let inst = null, lastPush = -1e9, last = null;
      return now => {
        if (NET.create) {
          if (!inst) inst = NET.create();
          if (now - lastPush < NET.HOP_MS * 0.8) return last;
          lastPush = now; return (last = inst.push(recentSpec[recentSpec.length - 1].spec));
        }
        const input = new Float32Array(NET.CONTEXT * NET.INPUTS);
        for (let k = 0; k < NET.CONTEXT; k++) {      // frame k counts back from now in HOP_MS steps; nearest stored
          const want = now - (NET.CONTEXT - 1 - k) * NET.HOP_MS; let best = recentSpec[0];
          for (const r of recentSpec) if (Math.abs(r.t - want) < Math.abs(best.t - want)) best = r;
          input.set(best.spec, k * NET.INPUTS);
        }
        return (last = NET.predict(input));
      };
    }
    const run1 = o.net ? runner(o.net) : null, run2 = o.net2 ? runner(o.net2) : null;
    function netPredict(ch, now) {
      if (!(run1 || run2) || !ch || !ch.spec) return null;
      recentSpec.push({t: now, spec: ch.spec}); while (recentSpec.length > 24) recentSpec.shift();
      const p1 = run1 && run1(now), p2 = run2 && run2(now);
      if (!p1 && !p2) return null;
      // the two votes, each at its weight, as one (root × fam) distribution; the pitch head of whichever has one (prefer net2, the streaming one)
      const w1 = p1 ? o.netWeight : 0, w2 = p2 ? o.net2Weight : 0, W = w1 + w2;
      const mix = (a, b, n) => Array.from({length: n}, (_, i) => ((p1 ? a[i] * w1 : 0) + (p2 ? b[i] * w2 : 0)) / W);
      return (lastNet = {root: mix(p1 && p1.root, p2 && p2.root, 13), fam: mix(p1 && p1.fam, p2 && p2.fam, 6), pitch: (p2 || p1).pitch, weight: W});
    }
    const FAM_OF = q => q === '5' ? 2 : /^sus/.test(q) ? 3 : (q === '°' || q === 'm7♭5') ? 4 : /^m/.test(q) && q !== 'maj7' ? 1 : 0;
    // the guitar's own tuning, learned from the chord spectra (an out-of-tune guitar's peaks all sit off
    // by the same amount; chroma ignores peaks more than 35 cents off, so a 40-cents-flat guitar would
    // lose nearly every note until this is learned). The page passes tracker.a4 to the next chroma call.
    let tuneX = 0, tuneY = 0, tuneW = 0, tuneCents = 0;
    function learnTuning(ch) {
      if (!ch || !(ch.tuneWeight > 0)) return;
      const total = tuneCents + ch.cents, a = 2 * Math.PI * total / 100, w = ch.tuneWeight;
      tuneX = tuneX * 0.97 + Math.cos(a) * w; tuneY = tuneY * 0.97 + Math.sin(a) * w; tuneW = tuneW * 0.97 + w;
      if (tuneW > 0 && Math.hypot(tuneX, tuneY) / tuneW > 0.5) {   // consistent evidence only
        const est = Math.atan2(tuneY, tuneX) * 100 / (2 * Math.PI);
        tuneCents = Math.abs(est) >= 8 ? est : 0;
      }
    }
    const history = [], listeners = {chord: [], chordend: []};
    const emit = (k, v) => listeners[k].forEach(f => f(v));
    function close(now) {
      if (!event) return;
      event.durationMs = now - event.startedAt; event.ended = true;
      const ev = event; event = null;
      if (ev.durationMs < o.minChordMs) { const i = history.indexOf(ev); if (i >= 0) history.splice(i, 1); return; }
      emit('chordend', ev);
    }
    function push(ch, now, onset, gated) {
      if (o.adaptTuning) learnTuning(ch);
      if (gated || !ch) {
        if (current && now - lastGood > o.releaseMs) { close(lastGood); current = null; }
        acc = null; accN = 0;
        return {chord: current, ranked: []};
      }
      const p = netPredict(ch, now);
      // a new strum starts a fresh average; its first frames are mostly pick noise, so wait them out
      if (onset) onsetAt = now;
      if (now - onsetAt < o.settleMs) { if (current) lastGood = now; acc = null; return {chord: current, ranked: []}; }
      if (!acc) { acc = {chroma: ch.chroma.slice(), bass: ch.bass.slice(), bassPc: ch.bassPc}; accN = 1; netAcc = p && {root: p.root.slice(), fam: p.fam.slice(), weight: p.weight}; netN = 1; }
      else {
        if (p && netAcc) { netN++; for (let i = 0; i < 13; i++) netAcc.root[i] += p.root[i]; for (let i = 0; i < 6; i++) netAcc.fam[i] += p.fam[i]; }
        accN++;
        for (let i = 0; i < 12; i++) { acc.chroma[i] += ch.chroma[i]; acc.bass[i] += ch.bass[i]; }
        if (ch.bassPc >= 0) acc.bassPc = acc.bassPc >= 0 ? acc.bassPc : ch.bassPc;
      }
      // the long memory: this strum plus everything since the chord began (so one quiet strum or a
      // bass note between stabs can't flip a major chord to a power chord)
      if (o.segmentWeight) {
        if (!seg) seg = {chroma: new Array(12).fill(0), bass: new Array(12).fill(0), bassPc: -1};
        for (let i = 0; i < 12; i++) { seg.chroma[i] = seg.chroma[i] * o.segmentDecay + ch.chroma[i]; seg.bass[i] = seg.bass[i] * o.segmentDecay + ch.bass[i]; }
      }
      const basis = !seg || !current ? acc : {chroma: acc.chroma.map((v, i) => v / accN + o.segmentWeight * seg.chroma[i] * (1 - o.segmentDecay)),
        bass: acc.bass.map((v, i) => v / accN + o.segmentWeight * seg.bass[i] * (1 - o.segmentDecay)), bassPc: acc.bassPc};
      const ranked = match(basis, o);
      if (netAcc && netAcc.weight) {                 // the network's vote: P(root) × P(family), averaged over the strum
        for (const x of ranked) x.score += netAcc.weight * (netAcc.root[x.root] / netN) * (netAcc.fam[FAM_OF(x.quality)] / netN);
        ranked.sort((a, b) => b.score - a.score);
      }
      let best = ranked[0];
      if (!best) return {chord: current, ranked};
      // stickiness: keep the chord on screen while it's still nearly the best explanation
      if (current && best.name !== current.name) {
        const cur = ranked.find(x => x.name === current.name);
        if (cur && best.score - cur.score < o.switchMargin) best = cur;
      }
      const margin = ranked.length > 1 ? best.score - ranked[1].score : 1;
      if (current && best.name === current.name) { lastGood = now; candidate = null; if (event) event.durationMs = now - event.startedAt; }
      else {
        // a new chord must stay the best for holdMs before it replaces the one on screen
        if (!candidate || candidate.name !== best.name) { candidate = best; candidateAt = now; }
        if (now - candidateAt >= o.holdMs) {
          close(now); current = best; lastGood = now; candidate = null;
          if (seg) { seg.chroma = acc.chroma.slice(); seg.bass = acc.bass.slice(); }   // a new chord: the long memory starts over
          event = {id: nextId++, name: best.name, root: best.root, quality: best.quality, notes: best.notes,
            score: best.score, margin, startedAt: now, durationMs: 0, ended: false};
          history.push(event); while (history.length > o.historySize) history.shift();
          emit('chord', event);
        } else if (current) lastGood = now;          // still the old chord until the new one is sure
      }
      return {chord: current, ranked, margin};
    }
    return {push, flush(now) { close(now); current = null; },
      setKey(key) { o.key = key; },               // {tonic, mode} or null: turns on the key prior (keyBonus)
      get a4() { return 440 * Math.pow(2, tuneCents / 1200); },   // pass to the next chroma() call
      get net() { return lastNet; },              // the network's last output (root, fam, pitch), if loaded
      get tuning() { return tuneCents; },
      on(k, f) { listeners[k].push(f); return () => { listeners[k] = listeners[k].filter(g => g !== f); }; },
      get history() { return history.map(e => ({...e})); }, clear() { history.length = 0; event = null; }};
  }

  /* ---------------------------------------------------------------- notes from the network
     The network's pitch head says, 49 times a frame, "this note is sounding" (MIDI 40..88). This turns
     that into note EVENTS shaped like the pitch engine's (midi, name, startedAt, durationMs…), so the two
     can be merged: YIN hears one clean note at a time with cents; the net also hears the notes that
     overlap it (double stops, a chord's notes, a bass note under a melody).
     Feed it: push(probs49, timeMs). A note starts when its probability clears `on` for `onFrames` frames
     running, and ends after `releaseMs` below `off`. */
  function createNoteTracker(opts = {}) {
    const o = {on: 0.7, off: 0.35, onFrames: 3, releaseMs: 120, minNoteMs: 60, onsetGate: 0, onsetWindow: 4, ...opts};   // on/off/onFrames swept on GuitarSet
    // onsetGate > 0: a note may only START if the net's onset head said "a note of this pitch starts now"
    // (probability above onsetGate) within the last onsetWindow frames; a note already sounding carries on regardless.
    // Separates a new note from a passing tone or a ringing harmonic (both have pitch, neither has an onset).
    const sinceOnset = new Int16Array(49).fill(99);
    const NAMES = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];
    const above = new Int8Array(49), live = new Array(49).fill(null), lastHigh = new Float64Array(49);
    const listeners = {note: [], noteend: []}, emit = (k, v) => listeners[k].forEach(f => f(v));
    let nextId = 1;
    function close(k, now) {
      const ev = live[k]; if (!ev) return; live[k] = null;
      ev.durationMs = Math.max(0, lastHigh[k] - ev.startedAt); ev.ended = true;
      if (ev.durationMs >= o.minNoteMs) emit('noteend', ev);
    }
    function push(p, now, onsetP) {
      for (let k = 0; k < 49; k++) {
        if (onsetP) sinceOnset[k] = onsetP[k] > o.onsetGate ? 0 : Math.min(sinceOnset[k] + 1, 99);
        if (p[k] > o.on) {
          above[k] = Math.min(above[k] + 1, 99); lastHigh[k] = now;
          if (!live[k] && above[k] >= o.onFrames && (!o.onsetGate || !onsetP || sinceOnset[k] <= o.onsetWindow)) {
            const midi = 40 + k, pc = midi % 12;
            live[k] = {id: 'n' + nextId++, midi, pitchClass: pc, name: NAMES[pc], octave: Math.floor(midi / 12) - 1,
              freq: 440 * Math.pow(2, (midi - 69) / 12), cents: 0, confidence: p[k], startedAt: now - (o.onFrames - 1) * 33, durationMs: 0, ended: false, source: 'net'};
            emit('note', live[k]);
          } else if (live[k]) { live[k].confidence = Math.max(live[k].confidence, p[k]); live[k].durationMs = now - live[k].startedAt; }
        } else {
          if (p[k] > o.off) { if (live[k]) lastHigh[k] = now; } else above[k] = 0;
          if (live[k] && now - lastHigh[k] > o.releaseMs) close(k, now);
        }
      }
    }
    return {push, flush(now) { for (let k = 0; k < 49; k++) close(k, now); },
      on(k, f) { listeners[k].push(f); return () => { listeners[k] = listeners[k].filter(g => g !== f); }; }};
  }

  return {fft, chroma, match, createTracker, createNoteTracker, TEMPLATES, QUALITIES, DEFAULTS, SH};
})();
if (typeof module !== 'undefined') module.exports = ChordFinder;

/* Song Compass — key finder (Phase 2).
   Pure music logic: no audio, no DOM. It reads the note events PitchEngine produces and answers
   "what key is this in, and how sure are we?". One global, KeyFinder, like PitchEngine.

   The method is Krumhansl–Schmuckler key finding:
     1. Add up how long each of the 12 pitch classes sounded (C, C♯ ... B, octave ignored).
        That 12-number list is the song's "pitch profile".
     2. Every key has a typical profile too: in C major, C, G and E sound most, the other white keys
        less, the black keys hardly at all. These "key profiles" come from listening experiments
        and from counting notes in thousands of real pieces.
     3. Compare the song's profile with all 24 key profiles (12 major + 12 minor) using correlation:
        +1 means "rises and falls in exactly the same places", 0 means unrelated. The best match wins.
   The gap between the winner and the runner-up says how sure we are. */
const KeyFinder = (() => {
  'use strict';

  /* Key profiles, index 0 = the tonic, then up a semitone at a time.
     Several published sets exist; test-keys.js scores them all and the default is the winner. */
  const PROFILES = {
    // Krumhansl & Kessler (1982): listeners rated how well each note "fit" after a key was set up
    krumhansl: {major: [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88],
                minor: [6.33, 2.68, 3.52, 5.38, 2.60, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17]},
    // Temperley (2007): note counts from the Kostka–Payne harmony textbook excerpts
    temperley: {major: [0.748, 0.060, 0.488, 0.082, 0.670, 0.460, 0.096, 0.715, 0.104, 0.366, 0.057, 0.400],
                minor: [0.712, 0.084, 0.474, 0.618, 0.049, 0.460, 0.105, 0.747, 0.404, 0.067, 0.133, 0.330]},
    // Aarden (2003): note counts from the Essen folk-song collection (melodies, like ours)
    aarden: {major: [17.7661, 0.145624, 14.9265, 0.160186, 19.8049, 11.3587, 0.291248, 22.062, 0.145624, 8.15494, 0.232998, 4.95122],
             minor: [18.2648, 0.737619, 14.0499, 16.8599, 0.702494, 14.4362, 0.702494, 18.6161, 4.56621, 1.93186, 7.37619, 1.75623]},
    // Albrecht & Shanahan (2013): note durations in a corpus of common-practice pieces
    albrecht: {major: [0.238, 0.006, 0.111, 0.006, 0.137, 0.094, 0.016, 0.214, 0.009, 0.080, 0.008, 0.081],
               minor: [0.220, 0.006, 0.104, 0.123, 0.019, 0.103, 0.012, 0.214, 0.062, 0.022, 0.061, 0.052]},
  };

  // Key names spelled the way the book spells them (pwa/app_data.json majKeys / minKeys;
  // test-keys.js asserts these match the book's data).
  const MAJ_NAMES = ['C', 'D♭', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];
  const MIN_NAMES = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'G♯', 'A', 'B♭', 'B'];
  const MAJOR_STEPS = [0, 2, 4, 5, 7, 9, 11], MINOR_STEPS = [0, 2, 3, 5, 7, 8, 10];   // natural minor
  const LETTERS = 'CDEFGAB', LETTER_PC = [0, 2, 4, 5, 7, 9, 11];
  const ACC = {'-2': '𝄫', '-1': '♭', '0': '', '1': '♯', '2': '𝄪'};

  /* The key's seven notes, spelled with one letter each (C D E F G A B in some order), which is
     what makes "E♭ major" contain A♭ and never G♯. Computed: start on the tonic's letter, take the
     next letter for each step, then add whatever sharp/flat makes that letter land on the right pitch. */
  function scaleOf(key) {
    const tonicLetter = LETTERS.indexOf(key.name[0]);
    const steps = key.mode === 'major' ? MAJOR_STEPS : MINOR_STEPS;
    return steps.map((st, i) => {
      const li = (tonicLetter + i) % 7, pc = (key.tonic + st) % 12;
      let acc = ((pc - LETTER_PC[li]) % 12 + 12) % 12; if (acc > 6) acc -= 12;   // -2..+2
      return {pc, name: LETTERS[li] + ACC[acc], acc, degree: i + 1};
    });
  }

  const KEYS = [];
  for (let t = 0; t < 12; t++) KEYS.push({tonic: t, mode: 'major', name: MAJ_NAMES[t]});
  for (let t = 0; t < 12; t++) KEYS.push({tonic: t, mode: 'minor', name: MIN_NAMES[t]});
  KEYS.forEach(k => {
    k.label = `${k.name} ${k.mode}`;
    k.scale = scaleOf(k);
    // a key "leans sharp" if its spelled scale uses sharps (or is C / A minor): decides how to name
    // the notes that fall outside it
    k.sharpish = !k.scale.some(n => n.acc < 0);
  });

  /* Name a pitch class inside a key: its scale spelling if it's in the key, otherwise the nearest
     sensible chromatic name (sharps in sharp keys, flats in flat keys). */
  function spell(pc, key) {
    const inKey = key.scale.find(n => n.pc === pc);
    if (inKey) return inKey.name;
    const SH = ['C', 'C♯', 'D', 'D♯', 'E', 'F', 'F♯', 'G', 'G♯', 'A', 'A♯', 'B'];
    const FL = ['C', 'D♭', 'D', 'E♭', 'E', 'F', 'G♭', 'G', 'A♭', 'A', 'B♭', 'B'];
    return (key.sharpish ? SH : FL)[pc];
  }
  const relativeOf = k => KEYS.find(o => o.mode !== k.mode && o.tonic === (k.mode === 'major' ? (k.tonic + 9) % 12 : (k.tonic + 3) % 12));

  /* Pearson correlation between two 12-number lists: how closely their ups and downs line up.
     (Subtract each list's average, then compare the leftovers; divide by their sizes so loudness
     or song length doesn't matter, only the shape.) */
  function correlate(a, b) {
    const ma = a.reduce((s, v) => s + v, 0) / 12, mb = b.reduce((s, v) => s + v, 0) / 12;
    let num = 0, da = 0, db = 0;
    for (let i = 0; i < 12; i++) { const x = a[i] - ma, y = b[i] - mb; num += x * y; da += x * x; db += y * y; }
    return da && db ? num / Math.sqrt(da * db) : 0;
  }

  /* Rank all 24 keys for a 12-number pitch profile. The key profile is rotated so its tonic sits
     on the key's pitch class: for D major, profile[0] lines up with D. */
  function rank(weights, profile = DEFAULTS.profile) {
    const P = PROFILES[profile];
    return KEYS.map(k => {
      const prof = k.mode === 'major' ? P.major : P.minor;
      const rotated = Array.from({length: 12}, (_, pc) => prof[(pc - k.tonic + 12) % 12]);
      return {key: k, r: correlate(weights, rotated)};
    }).sort((x, y) => y.r - x.r);
  }

  const DEFAULTS = {
    profile: 'albrecht',     // chosen by test-keys.js (see NOTES.md for the scores)
    capMs: 1500,             // a note held longer than this counts as this long (one drone can't rule)
    bassBoost: 0,            // extra weight for low notes (tried 0.5 and 1: both scored worse)
    halfLifeNotes: 64,       // older notes fade: 64 notes ago counts half, so a key change gets followed
    minNotes: 6,             // fewer notes than this: still listening
    minPitches: 4,           // fewer distinct pitch classes than this: still listening
    sureMargin: 0.2,         // winning scale family beats the next family by this much: "confident" (~98% right)
    homeMargin: 0.25,        // the key beats its own relative by this much: home is "clear" (~94% right)
    switchMargin: 0.02,      // a new key must beat the one on screen by this much to replace it
    sureHold: 0.7,           // once confident, stay so down to 70% of sureMargin
  };

  /* How much one note event adds to its pitch class. */
  function weightOf(ev, o) {
    const secs = Math.min(ev.durationMs, o.capMs) / 1000;
    const bass = ev.midi < 60 ? 1 + o.bassBoost * Math.min(1, (60 - ev.midi) / 20) : 1;   // E2 gets the full boost
    return secs * bass;
  }

  /* One-shot: the key of a list of note events (oldest first). */
  function analyse(events, opts = {}) {
    const f = create(opts); events.forEach(e => f.add(e)); return f.result();
  }

  /* A running key finder: add() each finished note, ask result() any time.

     What it reports, and how sure it is, comes in two layers (decided by testing, see NOTES.md):
       the SCALE FAMILY  e.g. "C major / A minor": the seven notes you're using. Reliable: right
                         ~93% of the time on chord arpeggios, 100% on tunes. It's also all Phase 3
                         needs, since a key and its relative share the same safe chords.
       the HOME note     C (major) or A (minor)? The note counts alone can't always tell, because the
                         two use the very same notes. Tunes: always right. Chord loops: ~72%. So it
                         is reported as a lean when the two are close, never as a fact. */
  function create(opts = {}) {
    const o = {...DEFAULTS, ...opts};
    const fade = Math.pow(0.5, 1 / o.halfLifeNotes);     // per-note multiplier that halves every halfLifeNotes
    let weights = new Array(12).fill(0), notes = 0, seconds = 0;
    let shown = null, wasSure = false;                    // last answer given, for stickiness
    const seen = new Set();

    function add(ev) {
      if (!ev || !(ev.durationMs > 0)) return;
      for (let i = 0; i < 12; i++) weights[i] *= fade;
      weights[ev.pitchClass] += weightOf(ev, o);
      notes++; seconds += ev.durationMs / 1000; seen.add(ev.pitchClass);
    }

    /* live: an optional note still ringing, counted provisionally so the answer moves while you hold it */
    function result(live) {
      let w = weights;
      if (live && live.durationMs > 0) { w = weights.slice(); w[live.pitchClass] += weightOf(live, o); }
      const n = notes + (live ? 1 : 0), pcs = new Set(seen); if (live) pcs.add(live.pitchClass);
      const ranked = rank(w, o.profile);
      // Stickiness: keep the key we showed last time unless a new one beats it clearly. Without
      // this the answer flickers between near-equal keys note by note.
      if (shown && ranked[0].key !== shown) {
        const i = ranked.findIndex(x => x.key === shown);
        if (ranked[0].r - ranked[i].r < o.switchMargin) ranked.unshift(...ranked.splice(i, 1));
      }
      const first = ranked[0], rel = relativeOf(first.key);
      const relEntry = ranked.find(x => x.key === rel);
      // the best key from a DIFFERENT family: how far ahead the winning family is
      const rival = ranked.find(x => x.key !== first.key && x.key !== rel);
      const familyMargin = first.r - rival.r, homeMargin = first.r - relEntry.r;
      const enough = n >= o.minNotes && pcs.size >= o.minPitches;
      const major = first.key.mode === 'major' ? first.key : rel, minor = first.key.mode === 'minor' ? first.key : rel;
      // once "confident", stay so until the lead falls well under the line (not a hair under it)
      const sure = familyMargin >= (wasSure ? o.sureMargin * o.sureHold : o.sureMargin);
      const state = !enough ? 'listening' : sure ? 'confident' : 'leaning';
      if (!live) { shown = enough ? first.key : null; wasSure = state === 'confident'; }   // a ringing note is provisional
      return {
        state,
        best: first.key, r: first.r,
        family: {major, minor, margin: familyMargin, label: `${major.label} / ${minor.label}`},
        home: {key: first.key, other: rel, margin: homeMargin, clear: homeMargin >= o.homeMargin},
        // 0..1 for a meter: how far the winning family is clear of the rest (sureMargin = 60%)
        confidence: enough ? Math.max(0, Math.min(1, familyMargin / (o.sureMargin / 0.6))) : 0,
        ranked: ranked.map(x => ({label: x.key.label, name: x.key.name, mode: x.key.mode, tonic: x.key.tonic, r: x.r})),
        weights: w.slice(), notes: n, pitches: pcs.size, seconds,
      };
    }

    return {add, result, reset() { weights = new Array(12).fill(0); notes = 0; seconds = 0; seen.clear(); shown = null; wasSure = false; }};
  }

  return {create, analyse, rank, correlate, scaleOf, spell, relativeOf, KEYS, PROFILES, DEFAULTS, MAJ_NAMES, MIN_NAMES};
})();
if (typeof module !== 'undefined') module.exports = KeyFinder;

const Suggest = (() => {
  'use strict';
  // the 45 progressions Fretloom counts its next moves from (degrees and qualities: not tied to any instrument)
  const B = {qualIv: {"5": [0, 7], "6": [0, 4, 7, 9], "7": [0, 4, 7, 10], "9": [0, 2, 4, 7, 10], "": [0, 4, 7], "m": [0, 3, 7], "m7": [0, 3, 7, 10], "maj7": [0, 4, 7, 11], "m7♭5": [0, 3, 6, 10], "°": [0, 3, 6], "sus2": [0, 2, 7], "sus4": [0, 5, 7], "add9": [0, 2, 4, 7], "7♭9": [0, 1, 4, 7, 10], "m6": [0, 3, 7, 9], "m9": [0, 2, 3, 7, 10]}, progs: [{"minor":false,"toks":[[0,0,""],[4,0,""],[5,0,"m"],[3,0,""]]},{"minor":false,"toks":[[5,0,"m"],[3,0,""],[0,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[5,0,"m"],[3,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[3,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[6,-1,""],[3,0,""]]},{"minor":false,"toks":[[5,0,"m"],[4,0,""],[3,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[2,0,"m"],[5,0,"m"],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[3,0,""],[0,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[4,0,""],[3,0,""],[0,0,""]]},{"minor":false,"toks":[[0,0,""],[2,0,"m"],[3,0,""],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[3,0,""],[5,0,"m"],[4,0,""]]},{"minor":false,"toks":[[0,0,""],[4,0,""],[5,0,"m"],[3,0,""],[0,0,""]]},{"minor":false,"toks":[[3,0,""],[0,0,""],[4,0,""],[5,0,"m"]]},{"minor":true,"toks":[[0,0,"m"],[5,0,""],[2,0,""],[6,0,""]]},{"minor":true,"toks":[[0,0,"m"],[3,0,"m"],[4,0,"m"]]},{"minor":true,"toks":[[0,0,"m"],[6,0,""],[5,0,""],[4,0,""]]},{"minor":false,"toks":[[5,0,"m"],[2,0,"m"],[3,0,""],[0,0,""]]},{"minor":true,"toks":[[0,0,"m"],[2,0,""],[6,0,""],[3,0,"m"]]},{"minor":false,"toks":[[0,0,"maj7"],[3,0,"maj7"]]},{"minor":false,"toks":[[0,0,""],[2,0,"m"],[5,0,"m"],[3,0,""]]},{"minor":false,"toks":[[0,0,"sus2"],[0,0,""],[0,0,"sus4"]]},{"minor":false,"toks":[[0,0,""],[1,0,""],[3,0,""],[0,0,""]]},{"minor":false,"toks":[[0,0,"add9"],[5,0,"m7"],[3,0,""]]},{"minor":false,"toks":[[1,0,"m7"],[4,0,"7"],[0,0,"maj7"]]},{"minor":false,"toks":[[0,0,"maj7"],[5,0,"7"],[1,0,"m7"],[4,0,"7"]]},{"minor":false,"toks":[[2,0,"m7"],[5,0,"7"],[1,0,"m7"],[4,0,"7"]]},{"minor":true,"toks":[[1,0,"m7♭5"],[4,0,"7♭9"],[0,0,"m"]]},{"minor":false,"toks":[[0,0,"maj7"],[3,0,"7"],[2,0,"m7"],[5,0,"7"]]},{"minor":false,"toks":[[0,0,"7"],[0,0,"7"],[0,0,"7"],[0,0,"7"],[3,0,"7"],[3,0,"7"],[0,0,"7"],[0,0,"7"],[4,0,"7"],[3,0,"7"],[0,0,"7"],[4,0,"7"]]},{"minor":true,"toks":[[0,0,"m"],[3,0,"m"],[4,0,"7"]]},{"minor":true,"toks":[[5,0,""],[6,0,""],[0,0,"m"]]},{"minor":false,"toks":[[0,0,""],[4,0,""],[5,0,"m"],[2,0,"m"],[3,0,""]]},{"minor":true,"toks":[[0,0,"m"],[5,0,""],[2,0,""],[6,0,""]]},{"minor":false,"toks":[[0,0,""],[5,0,"m"],[1,0,"m"],[4,0,""]]},{"minor":false,"toks":[[4,0,""],[3,0,""],[0,0,""]]},{"minor":false,"toks":[[0,0,""],[0,0,"7"],[3,0,""],[3,0,"m"]]},{"minor":false,"toks":[[0,0,""],[2,-1,""],[3,0,""]]},{"minor":false,"toks":[[3,0,""],[3,0,"m"],[0,0,""]]},{"minor":false,"toks":[[5,-1,""],[6,-1,""],[0,0,""]]},{"minor":false,"toks":[[6,-1,""],[0,0,""]]},{"minor":false,"toks":[[1,0,"m"],[4,0,""],[0,0,""]]},{"minor":false,"toks":[[0,0,""],[2,0,""],[3,0,""],[3,0,"m"]]},{"minor":false,"toks":[[3,0,""],[4,0,""],[2,0,"m"],[5,0,"m"]]},{"minor":false,"toks":[[0,0,""],[4,0,""],[5,0,"m"],[2,0,"m"],[3,0,""],[0,0,""],[3,0,""],[4,0,""]]},{"minor":true,"toks":[[0,0,"m"],[3,0,"m"],[6,0,""],[2,0,""]]}]};
  const K = KeyFinder;

  const MAJOR = [0, 2, 4, 5, 7, 9, 11], MINOR = [0, 2, 3, 5, 7, 8, 10];
  const stepsOf = key => key.mode === 'minor' ? MINOR : MAJOR;
  const LETTERS = 'CDEFGAB', LETTER_PC = [0, 2, 4, 5, 7, 9, 11], ACC = {'-2': '𝄫', '-1': '♭', 0: '', 1: '♯', 2: '𝄪'};
  // how many letters up each interval sits (a minor third is 2 letters up: C → E♭, never D♯)
  const LETTER_STEPS = [0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 6];

  const keyOf = (tonic, mode) => K.KEYS.find(k => k.tonic === tonic && k.mode === mode);

  /* ---------------------------------------------------------------- naming chords
     The root is spelled the way the key spells it; every other chord tone takes the letter its
     interval demands, so E7 in A minor is E G♯ B D, and B♭ in F is B♭ D F. */
  // A letter plus whatever sharp/flat makes it land on pitch class pc.
  function nameOn(letter, pc) {
    const l = LETTERS.indexOf(letter); let acc = ((pc - LETTER_PC[l]) % 12 + 12) % 12; if (acc > 6) acc -= 12;
    return letter + ACC[acc];
  }
  /* The root's letter comes from its place in the key: ♭VII in C is the 7th letter (B) lowered, so
     B♭, never A♯. A secondary dominant passes `letter` (a fifth above the chord it leads to). */
  function rootName(key, chord, letter) {
    if (letter) return nameOn(letter, chord.root);
    const [d, acc] = tokenOf(key, chord);
    if (acc === 0) return key.scale[d].name;
    // the book's rule: a chord NAME never needs a double sharp/flat (♭VI in D♭ is A, not B𝄫)
    const n = nameOn(key.scale[d].name[0], chord.root);
    return /𝄪|𝄫/.test(n) ? K.spell(chord.root, key) : n;
  }
  function spellChord(key, chord, letter) {
    const root = rootName(key, chord, letter), li = LETTERS.indexOf(root[0]);
    const iv = B.qualIv[chord.quality] || B.qualIv[''];
    const notes = iv.map(x => {
      const l = (li + LETTER_STEPS[x]) % 7, pc = (chord.root + x) % 12;
      let acc = ((pc - LETTER_PC[l]) % 12 + 12) % 12; if (acc > 6) acc -= 12;
      return LETTERS[l] + ACC[acc];
    });
    return {name: root + chord.quality, root, notes};
  }

  /* Roman numerals: the chord's place in the key. Upper case = major, lower = minor/diminished; a
     ♭ or ♯ in front means it sits outside the scale (♭VII in C is B♭). */
  const ROMAN = ['I', 'II', 'III', 'IV', 'V', 'VI', 'VII'];
  function tokenOf(key, chord) {                   // -> [degree 0–6, accidental -1/0/1, quality]
    const st = stepsOf(key), rel = (chord.root - key.tonic + 12) % 12;
    let d = st.indexOf(rel); if (d >= 0) return [d, 0, chord.quality];
    d = st.indexOf((rel + 1) % 12); if (d >= 0) return [d, -1, chord.quality];   // a flat degree (♭VII)
    d = st.indexOf((rel + 11) % 12); return [d, 1, chord.quality];               // a sharp degree (♯IV)
  }
  const chordOf = (key, [d, acc, q]) => ({root: (key.tonic + stepsOf(key)[d] + acc + 12) % 12, quality: q});
  function roman(key, chord) {
    const [d, acc, q] = tokenOf(key, chord), minorish = ['m', 'm7', 'm6', 'm9', '°', 'm7♭5'].includes(q);
    const num = minorish ? ROMAN[d].toLowerCase() : ROMAN[d];
    const suf = q === 'm' ? '' : q.startsWith('m') && q !== 'maj7' ? q.slice(1) : q;   // ii7, not iim7
    return (acc < 0 ? '♭' : acc > 0 ? '♯' : '') + num + suf;
  }
  function describe(key, chord, extra = {}) {
    const s = spellChord(key, chord, extra.letter);
    return {root: chord.root, quality: chord.quality, name: s.name, notes: s.notes, roman: roman(key, chord), token: tokenOf(key, chord), ...extra};
  }

  /* ---------------------------------------------------------------- safe: the key's own chords
     Built by stacking every other scale note on each step (1-3-5, 2-4-6 …) and reading off whether
     the thirds come out major or minor. Not a lookup table: test-suggest.js checks it against the
     book's palette. In a minor key the major V (from the harmonic minor) is listed too: it's how
     minor songs get home, so common it's practically part of the key. */
  const FUNCTION = {major: ['home', 'prepares', 'floats', 'lifts', 'pulls home', 'sad side', 'tense'],
                    minor: ['home', 'tense', 'bright side', 'deepens', 'soft pull', 'lifts', 'leads on']};
  function safe(key) {
    const st = stepsOf(key), out = [];
    for (let d = 0; d < 7; d++) {
      const r = st[d], third = (st[(d + 2) % 7] - r + 12) % 12, fifth = (st[(d + 4) % 7] - r + 12) % 12;
      const q = third === 4 && fifth === 7 ? '' : third === 3 && fifth === 7 ? 'm' : third === 3 && fifth === 6 ? '°' : '?';
      out.push(describe(key, {root: (key.tonic + r) % 12, quality: q}, {role: FUNCTION[key.mode][d]}));
    }
    if (key.mode === 'minor') out.push(describe(key, {root: (key.tonic + 7) % 12, quality: ''}, {role: 'pulls home hard', note: 'from the harmonic minor'}));
    return out;
  }

  /* ---------------------------------------------------------------- next moves
     Count, in the book's progressions (which loop, so the last chord leads back to the first), how
     often each chord follows each other one. Major-key songs learn from the major progressions,
     minor from minor. Then explain each move. */
  const TRANSITIONS = {major: {}, minor: {}};
  for (const p of B.progs) {
    const T = TRANSITIONS[p.minor ? 'minor' : 'major'], toks = p.toks;
    toks.forEach((t, i) => {
      const nx = toks[(i + 1) % toks.length], from = `${t[0]},${t[1]}`;   // match on the degree, not the 7th/9th
      if (toks.length < 2 || `${nx[0]},${nx[1]}` === from) return;
      const k = `${nx[0]},${nx[1]},${nx[2]}`;
      (T[from] = T[from] || {})[k] = (T[from][k] || 0) + 1;
    });
  }
  function moveWhy(key, from, to) {
    const [fd, fa] = tokenOf(key, from), [td, ta] = tokenOf(key, to), minor = key.mode === 'minor';
    if (td === 0 && ta === 0) return fd === 4 ? 'the strongest way home (a perfect cadence)' : fd === 3 ? 'the soft "amen" way home (plagal)' : fa < 0 && fd === 6 ? 'rock\'s way home, a step up' : 'back home';
    if (td === 4 && ta === 0) return 'builds tension that wants to go home';
    if (fd === 4 && td === 5 && !minor) return 'the deceptive move: sounds like it\'s going home, then doesn\'t';
    if (td === 3 && ta === 0) return minor ? 'darkens and deepens' : 'opens up, lifts';
    if (td === 5 && ta === 0) return minor ? 'lifts into the brighter side' : 'turns wistful, the relative minor';
    if (td === 1 && ta === 0) return 'sets up the V';
    if (td === 2 && ta === 0) return minor ? 'steps into the relative major' : 'a gentle, floating step';
    if (td === 6 && ta < 0) return 'rock\'s borrowed flat seven';
    if (td === 6) return minor ? 'steps up toward the relative major' : 'tense, leans home';
    return 'a common move';
  }
  function nextMoves(key, current, {limit = 5} = {}) {
    if (!current) return [];
    const T = TRANSITIONS[key.mode], [d, acc] = tokenOf(key, current), counts = T[`${d},${acc}`] || {};
    const total = Object.values(counts).reduce((a, b) => a + b, 0);
    let out = Object.entries(counts).map(([k, n]) => {
      const [nd, na, q] = k.split(','), c = chordOf(key, [+nd, +na, q]);
      return describe(key, c, {count: n, share: n / total, why: moveWhy(key, current, c)});
    }).sort((a, b) => b.count - a.count);
    // a chord the library never leaves from: fall back on the basic pull of harmony (toward V, then I)
    if (!out.length) out = [[4, 0, ''], [0, 0, key.mode === 'minor' ? 'm' : ''], [3, 0, key.mode === 'minor' ? 'm' : '']]
      .map(t => describe(key, chordOf(key, t), {count: 0, share: 0, why: moveWhy(key, current, chordOf(key, t))}));
    return out.slice(0, limit);
  }

  return {safe, nextMoves, spellChord, roman, tokenOf, chordOf, describe, keyOf};
})();


/* ---------------- the circle of fifths: majors outside, their relative minors inside. A key's seven chords sit together
   as one lit wedge (IV–I–V outside, ii–vi–iii inside), so distance on the wheel is distance in harmony. */
const cpSame = (a, b) => a && b && a.root === b.root && a.quality === b.quality;
const CP_COF = [0, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5], CP_R = {out: 212, mid: 158, inn: 110, hub: 104};
const cpPolar = (r, deg) => [220 + r * Math.sin(deg * Math.PI / 180), 220 - r * Math.cos(deg * Math.PI / 180)];
const cpArc = (r, a0, a1) => { const [x0, y0] = cpPolar(r, a0), [x1, y1] = cpPolar(r, a1); return `M${x0} ${y0}A${r} ${r} 0 0 1 ${x1} ${y1}`; };
function cpSector(r0, r1, a0, a1) {
  const [x0, y0] = cpPolar(r1, a0), [x1, y1] = cpPolar(r1, a1), [x2, y2] = cpPolar(r0, a1), [x3, y3] = cpPolar(r0, a0);
  return `M${x0} ${y0}A${r1} ${r1} 0 0 1 ${x1} ${y1}L${x2} ${y2}A${r0} ${r0} 0 0 0 ${x3} ${y3}Z`;
}
function cpCell(c) {
  if (!c) return null;
  const minorish = ['m', 'm7', 'm6', 'm9', '°', 'm7♭5'].includes(c.quality);
  return minorish ? {ring: 'inn', i: CP_COF.indexOf((c.root + 3) % 12), dim: ['°', 'm7♭5'].includes(c.quality)} : {ring: 'out', i: CP_COF.indexOf(c.root)};
}


/* ================================================================ the microphone, for Create
   Brought across from the mandolin book's Mic (listen.js) without its ring buffer: Create only records. The stream is
   opened inside the Record tap (an iPhone asks there, and needs its audio session switched to play-and-record for the
   length of the take). Whatever ends the take keeps it: Stop, leaving the page, the screen going dark all end the
   recorder, and the recorder hands over what was played so far. */
const Mic = {ok: false, stream: null, rec: null,
  async start() {
    if (this.ok) return true;
    try {
      if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) return false;
      try { if (navigator.audioSession) navigator.audioSession.type = 'play-and-record'; } catch (e) {}   // iPhone, iPad: capture needs a record session
      this.stream = await navigator.mediaDevices.getUserMedia({audio: {echoCancellation: false, noiseSuppression: false, autoGainControl: false}});
      this.ok = true; return true;
    } catch (e) { this.stop(); return false; }
  },
  get recording() { return !!(this.rec && this.rec.state === 'recording'); },
  // the open stream recorded to a file (m4a on an iPhone, webm elsewhere); onDone({blob, secs}) runs when the take ends, whoever ends it
  record(onDone) {
    if (!this.ok || !this.stream || typeof MediaRecorder === 'undefined' || this.recording) return false;
    try {
      const rec = new MediaRecorder(this.stream), chunks = [], t0 = performance.now();
      rec.ondataavailable = e => { if (e.data && e.data.size) chunks.push(e.data); };
      rec.onstop = () => { if (this.rec === rec) this.rec = null; onDone({blob: new Blob(chunks, {type: rec.mimeType || 'audio/webm'}), secs: (performance.now() - t0) / 1000}); };
      rec.start(); this.rec = rec; return true;
    } catch (e) { this.rec = null; return false; }
  },
  stopRecording() { const r = this.rec; if (r && r.state !== 'inactive') try { r.stop(); } catch (e) {} },
  stop() {
    this.stopRecording();                                 // before the stream goes: the recorder still has its last chunk to hand over
    try { this.stream && this.stream.getTracks().forEach(t => t.stop()); } catch (e) {}
    try { if (navigator.audioSession) navigator.audioSession.type = 'playback'; } catch (e) {}
    this.ok = false; this.stream = null;
  }};
// a hidden page lets go of the microphone (the orange dot, the record session); the take so far is kept
if (typeof document !== 'undefined') document.addEventListener('visibilitychange', () => { if (document.hidden && Mic.ok) Mic.stop(); });


/* ================================================================ reading a memo: the key, the notes, the chords in it
   Pure (no page, no microphone): samples in, a reading out, so Node can measure it on takes (attic/create_accuracy.py).
   Ported from the mandolin book (Sunburst, pwa/src/memo_read.js); the engines are this book's Song Compass (pwa/compass/,
   NOTES.md), untouched and steered by options only:
     PitchEngine   YIN + onsets + a note tracker: one note at a time, so it reads the single-note line
     ChordFinder   FFT → chromagram → chord templates (+ the trained networks when they are loaded), a chord tracker
     KeyFinder     Krumhansl–Schmuckler over everything heard
   A memo mixes melody, double stops and strummed chords, so both engines hear the whole take, as the Sketchpad ran them
   side by side: the pitch tracker on the filtered sound, the chord tracker on the raw sound, the pitch tracker's onsets
   marking each strum. What decides which engine is believed, moment by moment, is how many notes are sounding (voices():
   spectral peaks that are not overtones of a lower peak). One voice: the pitch tracker's note stands. Two or more: the
   notes come from the spectrum (or the network's pitch head when it is loaded and asked for).
   What a guitar changed (each measured on takes built from real acoustic guitar notes, attic/create_accuracy.py):
     · its open strings ring on under a line for seconds, so three notes sounding do not make a chord: a chord is named
       only where a stroke raised three notes together (struck()). Double stops and single lines are left without chords;
       so is a chord picked one string at a time;
     · voices() follows overtones to the twentieth, reads a low string's pitch from its partials, puts back a fundamental
       a phone's microphone lost, and does not count the thump of the guitar's body as a string;
     · a bare scale fits the key a fourth up nearly as well as its own, so among keys that fit about alike the one the
       take begins and ends on is taken (homeMargin), and the other is the second key offered. */
const MemoRead = (() => {
  // the guitar's range, low E (E2, 82 Hz) to the 24th fret of the high E. The engines' own defaults are a guitar's (the
  // pitch tracker 70–1400 Hz behind a 180 Hz high-pass, the chord finder 65–2100 Hz with the bass under 260 Hz), and so
  // are the chord finder's habits the mandolin turns off (bassWeight, learnedBlend, segmentWeight): all left as they are
  // Koa: the ukulele's range. Standard GCEA re-entrant tuning runs from C4 (261.6 Hz, the open C string) to C6 at the
  // 15th fret of the A string; a low-G uke reaches G3. So the engines are steered off a guitar's low end: the pitch
  // tracker starts at 180 Hz behind a 150 Hz high-pass, the chord finder starts at 180 Hz and counts nothing as bass
  // (a re-entrant uke's lowest string is not its root), and, as the mandolin book did for its high, short-ringing
  // strings, the guitar-trained habits are off (bassWeight, learnedBlend, segmentWeight).
  const RANGE = {pitch: {minFreq: 180, maxFreq: 1400, highpass: 150, lowpass: 2600},
    chord: {minFreq: 180, maxFreq: 2600, bassMax: 0, bassWeight: 0, learnedBlend: 0, segmentWeight: 0}, lo: 55, hi: 88};
  const DEFAULTS = {
    vocab: ['', 'm', '7'],        // the chords named. With m7 and maj7 added more coloured chords get their full name (33 of 48
                                  // against 14) but plain chords pick up sevenths they do not have (9 of 72 plain rows lost)
    nets: false,                  // let the trained networks vote when the page has loaded them (chord-net.js, chord-net2.js). Off, and
                                  // not built in: on 148 takes of real guitar notes they named 295 and 293 of 308 strummed chords
                                  // against the templates' 296, got fewer whole rows right (60 and 58 of 72 against 64), put chords
                                  // on 5 and 4 single lines of 48 against 1, and took three to four times as long to read
    notes: 'voices',              // where the notes inside chords and double stops come from: 'voices' (the spectrum), 'net' (the network), 'yin' (none)
    keyFrom: 'mix',               // 'mix': melody notes + the chords' notes; 'notes': every note heard, no chords
    twoPass: true,                // read the chords again once the key is known (the tracker's key prior)
    keyCapMs: 500,                // a note counts toward the key for this long at most: an open string left ringing is not a long note
    homeMargin: .1,               // how nearly as well a key must fit to be taken for where the take begins and ends (0: off; .25 and up cost keys)
    minChordMs: 700, flickerMs: 400, minNoteMs: 70, polyRel: .3, faintRel: .15, polyShare: .5, heldShare: .5, fitMin: .75, fitSure: .9, maxVoices: 6, voiceMs: 130,
    // a chord must have been struck. strokeRatio: how much louder the newest 20 ms than just before makes a stroke;
    // riseAt: the block compared starts after the pick's own noise; rise: a note counts as struck when it is at least as
    // loud as before the stroke (a ringing string has faded); judgeMs, fadeRel: a chord is judged while it is still loud
    strike: true, strokeRatio: 1.5, riseAt: 210, rise: 1, judgeMs: 2500, fadeRel: .15,
    fine: true, under: false, strings: true,   // voices(): see there (under is for a guitar's lost low fundamentals: a uke has none that low)
    chops: false, chopAt: 110, chopScore: .8, chopFall: .3, chopAlike: .8,   // the mandolin's muted strokes: off for a guitar
    pitch: {}, chord: {},         // overrides handed to the engines
  };

  // the live page's microphone chain for the pitch tracker (RBJ biquads, as Web Audio's BiquadFilter)
  function biquad(x, sr, type, f, q = .707) {
    const w = 2 * Math.PI * f / sr, cs = Math.cos(w), al = Math.sin(w) / (2 * q);
    const b0 = type === 'hp' ? (1 + cs) / 2 : (1 - cs) / 2, b1 = type === 'hp' ? -(1 + cs) : 1 - cs, a0 = 1 + al, a1 = -2 * cs, a2 = 1 - al;
    const y = new Float32Array(x.length); let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
    for (let i = 0; i < x.length; i++) { const v = (b0 * x[i] + b1 * x1 + b0 * x2 - a1 * y1 - a2 * y2) / a0; x2 = x1; x1 = x[i]; y2 = y1; y1 = v; y[i] = v; }
    return y;
  }
  let hannN = 0, hannW = null;
  const hann = n => { if (hannN !== n) { hannN = n; hannW = Float32Array.from({length: n}, (_, i) => .5 - .5 * Math.cos(2 * Math.PI * i / (n - 1))); } return hannW; };
  const near = (f, g) => Math.abs(1200 * Math.log2(f / g)) < 40;

  // the notes sounding in one block: spectral peaks, lowest first, each either an overtone of one already found or a new voice.
  // Re-tuned for a guitar (attic/create_accuracy.py, real acoustic notes):
  //   · its low strings reach down to 82 Hz, so their overtones are followed up to the twentieth (a mandolin's to the twelfth);
  //   · at 82 Hz a block's frequency steps are a semitone wide, so a low voice's pitch is taken from its second and third
  //     partials, which are read two and three times as finely (fine);
  //   · a phone's microphone loses a low string's fundamental: when the note an octave under a peak has its third and fifth
  //     partials standing (which the peak's own note cannot make), the voice is that lower note (under);
  //   · a pluck thumps the guitar's body (near 100 and 200 Hz): a peak with no partial above it is marked as no string.
  // A voice is as loud as its loudest low partial, and a faint lowest peak still counts when the second and third stand on it.
  function voices(buf, sr, {lo, hi, polyRel, fine = true, under = true}) {
    const N = buf.length, w = hann(N), re = new Float32Array(N), im = new Float32Array(N);
    for (let i = 0; i < N; i++) re[i] = buf[i] * w[i];
    ChordFinder.fft(re, im);
    const fLo = 440 * Math.pow(2, (lo - .5 - 69) / 12), fHi = 440 * Math.pow(2, (hi + .5 - 69) / 12);
    const kLo = Math.max(2, Math.floor(fLo * N / sr)), kHi = Math.min(N / 2 - 2, Math.ceil(Math.min(6000, fHi * 4) * N / sr));
    const mag = new Float32Array(kHi + 2); let top = 0;
    for (let k = kLo - 1; k <= kHi + 1; k++) mag[k] = Math.hypot(re[k], im[k]);
    const pk = [];
    for (let k = kLo; k <= kHi; k++) { const m = mag[k]; if (m > mag[k - 1] && m >= mag[k + 1]) { pk.push(k); if (m > top) top = m; } }
    const peaks = [];
    for (const k of pk) {
      const m = mag[k]; if (m < top * .02) continue;
      const a = Math.log(mag[k - 1] + 1e-12), b = Math.log(m + 1e-12), g = Math.log(mag[k + 1] + 1e-12);
      peaks.push({f: (k + Math.max(-.5, Math.min(.5, (a - g) / (2 * (a - 2 * b + g) || 1)))) * sr / N, m});
    }
    const at = (f, cents = 40) => { let best = null; for (const q of peaks) if ((!best || q.m > best.m) && Math.abs(1200 * Math.log2(q.f / f)) < cents) best = q; return best; };
    const found = [];
    for (const q of peaks) {
      if (found.some(v => { const h = Math.round(q.f / v.f); return h >= 1 && h <= 20 && near(q.f, v.f * h); })) continue;   // an overtone
      if (q.f > fHi) continue;
      let f = q.f, m = q.m;
      let loud = q;                               // the voice's loudest low partial: its loudness, and where to watch it rise
      if (under && f / 2 >= fLo) { const h3 = at(f * 1.5), h5 = at(f * 2.5); if (h3 && h5 && h3.m >= top * .06 && h5.m >= top * .03) { f = (f / 2 + h3.f / 3) / 2; if (h3.m > loud.m) loud = h3; m = loud.m; } }
      const wide = fine && f < 200 ? 70 : 40, p2 = at(f * 2, wide), p3 = at(f * 3, wide);
      if (!(m >= top * .06 || (p2 && p3 && p2.m >= top * .06 && p3.m >= top * .06))) continue;
      if (fine && f < 200 && (p2 || p3)) f = ((p2 ? p2.f / 2 : 0) + (p3 ? p3.f / 3 : 0)) / ((p2 ? 1 : 0) + (p3 ? 1 : 0));
      for (const x of [p2, p3]) if (x && x.m > loud.m) loud = x;
      found.push({f, m: loud.m, ref: loud.f, string: !!(p2 || p3)});
    }
    const big = Math.max(0, ...found.map(v => v.m));
    const out = found.filter(v => v.m >= big * polyRel).map(v => ({midi: Math.round(69 + 12 * Math.log2(v.f / 440)), m: v.m, ref: v.ref, string: v.string}));
    out.peaks = peaks;                              // every peak of the block: what a later block's voices are measured against
    return out;
  }

  // voices frame by frame → note events: a note counts once it has sounded four frames and ends 130 ms after it was last heard.
  // The block is 170 ms long, so a note is first seen about 100 ms after it began: its start is set back by that much.
  function voiceTracker(onEnd) {
    const live = new Map(), end = n => { if (n.run >= 4) onEnd({midi: n.midi, at: n.first - 100, ms: n.last - n.first + 100}); };
    return {push(vs, now) {
      const here = new Set(vs.map(v => v.midi));
      for (const m of here) { const n = live.get(m); if (n) { n.last = now; n.run++; } else live.set(m, {midi: m, first: now, last: now, run: 1}); }
      for (const [m, n] of live) if (!here.has(m) && (n.run < 4 || now - n.last > 130)) { live.delete(m); end(n); }
    }, flush() { for (const n of live.values()) end(n); live.clear(); }};
  }

  async function read(x, sr, opts = {}) {
    const o = {...DEFAULTS, ...opts}, R = RANGE;
    const pOpts = {...PitchEngine.DEFAULTS, ...R.pitch, ...o.pitch}, cOpts = {...R.chord, qualities: o.vocab, ...(o.nets ? {} : {net: null, net2: null}), ...o.chord};
    // the room: the quietest twentieth of the take, played first so the noise gate learns it before the music starts
    const blk = Math.round(sr * .05), lv = [];
    for (let i = 0; i + blk <= x.length; i += blk) { let s = 0; for (let j = i; j < i + blk; j++) s += x[j] * x[j]; lv.push(Math.sqrt(s / blk)); }
    lv.sort((a, b) => a - b);
    const floor = Math.min(.004, Math.max(.0008, lv.length ? lv[Math.floor(lv.length * .05)] : 0));
    const N = 8192, lead = Math.max(N, Math.round(sr * .7)), tail = Math.round(sr * .25), y0 = new Float32Array(lead + x.length + tail);
    let seed = 9; const amp = floor * Math.sqrt(3);
    for (let i = 0; i < y0.length; i++) { seed = (seed * 16807) % 2147483647; if (i < lead || i >= lead + x.length) y0[i] = (seed / 2147483647 * 2 - 1) * amp; }
    y0.set(x, lead);
    const yf = biquad(biquad(y0, sr, 'hp', pOpts.highpass), sr, 'lp', pOpts.lowpass), t0 = lead / sr * 1000;

    const an = PitchEngine.createAnalyzer(sr, pOpts), yinNotes = [], extra = [], onsets = [], strokes = [];
    an.tracker.on('noteend', e => yinNotes.push({midi: e.midi, at: e.startedAt - t0, ms: e.durationMs, src: 'yin'}));
    const frames = [];                              // every chord frame: {now, s, onset, quiet, nv}
    const vt = voiceTracker(e => { extra.push({midi: e.midi, at: e.at - t0, ms: e.ms, src: 'voices'}); });
    const hop = Math.round(sr / 60), W = Math.round(sr * .02), was = [0, 0, 0]; let onset = false;
    for (let s = 0, k = 0; s + N <= y0.length; s += hop, k++) {
      const now = (s + N) / sr * 1000, v = an.process(yf.subarray(s + N - 4096, s + N), now);
      if (v.onset) { onset = true; onsets.push(now); }
      // a pick stroke: the newest 20 ms of the raw sound louder than the quietest of the three before it. The pitch
      // tracker's own onsets are tuned to start notes and miss a strum made over a chord still ringing; this is looser
      let e = 0; for (let j = s + N - W; j < s + N; j++) e += y0[j] * y0[j];
      if (v.gate != null && v.rms >= v.gate && e > o.strokeRatio * o.strokeRatio * Math.min(was[0], was[1], was[2]) && (!strokes.length || now - strokes[strokes.length - 1] > 80)) strokes.push(now);
      was[k % 3] = e;
      if (k % 2) continue;                          // the chord finder and the voices at 30 frames a second, as the networks were trained
      const quiet = v.gate == null || v.rms < v.gate;
      // a block that straddles a pick stroke is full of noise peaks: it says nothing about how many notes are sounding
      // (voices are counted at two levels: clearly there, for the notes; and faintly there, for a chord's quietest string)
      const all = quiet ? [] : voices(y0.subarray(s, s + N), sr, {lo: R.lo, hi: R.hi, polyRel: o.faintRel, fine: o.fine, under: o.under}), big = Math.max(0, ...all.map(v => v.m));
      const vs = all.filter(v => v.m >= big * o.polyRel), blur = vs.length > o.maxVoices;
      if (!blur) vt.push(vs, now);
      frames.push({now, s, quiet, onset, rms: v.rms, nv: blur ? -1 : vs.length, faint: blur ? null : all.map(q => q.midi), mag: blur ? null : new Map(all.filter(q => q.string || !o.strings).map(q => [q.midi, q])), peaks: all.peaks || []});
      onset = false;
      if (o.breathe && k % 120 === 119) await o.breathe();
    }
    an.flush(y0.length / sr * 1000); vt.flush();
    // how much of a stretch of time had at least n notes sounding
    const share = (a, b, n) => { let all = 0, p = 0; for (const f of frames) if (f.now >= a && f.now <= b && f.nv >= 0) { all++; if (f.nv >= n) p++; } return all ? p / all : 0; };
    // how many different notes sounded through at least half of a stretch of time, faint ones included: a strummed chord
    // holds three, a double stop two, a line one (and whatever open string rings under it)
    const held = (a, b) => { const n = new Map(); let all = 0;
      for (const f of frames) if (f.now >= a && f.now <= b && f.faint) { all++; for (const m of new Set(f.faint.map(q => (q % 12 + 12) % 12))) n.set(m, (n.get(m) || 0) + 1); }
      return [...n.values()].filter(c => c >= all * o.heldShare).length; };
    // what each pick stroke set sounding: the notes louder in the block after it than in the block before it. A strum
    // raises three or more at once; a picked note, one; a double stop, two. A guitar's open strings ring on under a line
    // for seconds, so "three notes sounding" alone does not make a chord here.
    const rises = strokes.map(t => {
      let A = null, B = null;
      for (const f of frames) {
        if (f.now <= t - 10) { A = f; continue; }
        if (f.now > t + o.riseAt + 300) break;
        if (f.now >= t + o.riseAt && f.mag && f.mag.size) { B = f; break; }
      }
      if (!B) return {t, up: null};                 // nothing clear to compare: not known
      // each voice against the same place in the spectrum before the stroke (not against the voices found there: a string
      // ringing an octave over a lower note is hidden in that note until it stops, and would seem to begin)
      const was = f => { let best = 0; if (A && !A.quiet) for (const q of A.peaks) if (q.m > best && near(q.f, f)) best = q.m; return best; };
      const big = Math.max(...[...B.mag.values()].map(v => v.m));
      return {t, up: [...B.mag].filter(([, v]) => v.m >= big * o.faintRel && v.m >= o.rise * was(v.ref)).map(([m]) => m)};
    });
    // a chord was played, not left ringing: some stroke in it raised three notes together (a strum). A chord picked one
    // string at a time is not told from a tune over ringing open strings, so it is not named (measured: naming them named
    // twice as many single lines)
    const struck = c => rises.some(r => r.up && r.up.length >= 3 && r.t >= c.at + t0 - 350 && r.t <= c.at + t0 + c.ms - 150);
    // a chord left to ring fades to one or two strings: it is judged on the part of it that is still loud
    const loudEnd = (a, b) => { let peak = 0, end = a;
      for (const f of frames) if (f.now >= a && f.now <= b && f.rms > peak) peak = f.rms;
      for (const f of frames) if (f.now >= a && f.now <= b && f.rms >= peak * o.fadeRel) end = f.now;
      return Math.max(Math.min(end, a + o.judgeMs), Math.min(b, a + o.minChordMs)); };
    // chords: the tracker over every frame; an event counts when three notes sounded through it and it was struck
    async function chordPass(key, netNotes) {
      const T = ChordFinder.createTracker(cOpts), out = [], runner = new Map();
      if (key) T.setKey(key);
      const NT = netNotes ? ChordFinder.createNoteTracker() : null;
      if (NT) NT.on('noteend', e => netNotes.push({midi: e.midi, at: e.startedAt - t0, ms: e.durationMs, src: 'net'}));
      let cur = null, fit = 0, fitN = 0;
      T.on('chordend', e => {
        const alt = [...runner.values()].sort((a, b) => b.n - a.n)[0], a = e.startedAt, b = e.startedAt + e.durationMs;
        out.push({root: e.root, quality: e.quality, at: a - t0, ms: e.durationMs, fit: fitN ? fit / fitN : 0,
          alt: alt ? {root: alt.root, quality: alt.quality, margin: alt.margin / alt.n} : null});
      });
      for (let k = 0; k < frames.length; k++) {
        const f = frames[k];
        if (o.breathe && k % 60 === 59) await o.breathe();
        if (!f.quiet && !f.ch) f.ch = ChordFinder.chroma(y0.subarray(f.s, f.s + N), sr, {...cOpts, a4: T.a4});
        const r = T.push(f.quiet ? null : f.ch, f.now, f.onset, f.quiet);
        if (NT && T.net) NT.push(T.net.pitch, f.now);
        const name = r.chord && r.chord.name;
        if (name !== cur) { cur = name; runner.clear(); fit = 0; fitN = 0; }
        if (r.chord && r.ranked && r.ranked.length > 1) {
          const second = r.ranked.find(c => c.name !== name), first = r.ranked.find(c => c.name === name);
          if (first) { fit += first.score; fitN++; }
          if (second && first) { const t = runner.get(second.name) || {root: second.root, quality: second.quality, n: 0, margin: 0}; t.n++; t.margin += first.score - second.score; runner.set(second.name, t); }
        }
      }
      T.flush(y0.length / sr * 1000); if (NT) NT.flush(y0.length / sr * 1000);
      // the same chord carried across a flicker (a moment of something else, or of its own seventh) is one chord; then a
      // chord counts when it lasted, two or more notes sounded for most of it, and three were held through it
      const third = q => /^m(?!aj)/.test(q) || q === '°' ? 'm' : 'M', same = (a, b) => a.root === b.root && third(a.quality) === third(b.quality);
      const join = (a, b) => { const long = a.ms >= b.ms ? a : b; return {...long, at: a.at, ms: b.at + b.ms - a.at, fit: (a.fit * a.ms + b.fit * b.ms) / (a.ms + b.ms)}; };
      let ev = out.slice();
      for (let i = 1; i + 1 < ev.length; i++) if (ev[i].ms < o.flickerMs && same(ev[i - 1], ev[i + 1])) { ev.splice(i - 1, 3, join(ev[i - 1], ev[i + 1])); i--; }
      for (let i = 0; i + 1 < ev.length; i++) if (same(ev[i], ev[i + 1]) && ev[i + 1].at - ev[i].at - ev[i].ms <= o.flickerMs) { ev.splice(i, 2, join(ev[i], ev[i + 1])); i--; }
      ev.forEach(c => { const end = loudEnd(c.at + t0, c.at + t0 + c.ms); c.share = share(c.at + t0, end, 2); c.held = held(c.at + t0 + 100, end); c.struck = !o.strike || struck(c); });
      // (three held notes, or two when the sound fits the chord's pattern closely: a chord's fifth can hide in the twelfth of its lowest string)
      if (o.debug) heardAll = ev.map(c => ({...c}));
      const kept = ev.filter(c => c.ms >= o.minChordMs && c.share >= o.polyShare && c.struck && (c.fit >= o.fitSure || (c.held >= 3 && c.fit >= o.fitMin)));
      // chops: a muted stroke is over before the tracker has settled, and one stroke alone is a thin thing to name a chord
      // from. So every stroke that dies at once and falls outside a ringing chord gives its chromagram (the three blocks that
      // hold the most of it); strokes running that sound alike are added up, and two or more of them name one chord
      if (o.chops) {
        const hits = [], cos = (a, b) => { let d = 0, x = 0, y = 0; for (let q = 0; q < 12; q++) { d += a[q] * b[q]; x += a[q] * a[q]; y += b[q] * b[q]; } return x && y ? d / Math.sqrt(x * y) : 0; };
        for (const t of onsets) {
          if (kept.some(c => t >= c.at + t0 - 120 && t <= c.at + t0 + c.ms)) continue;
          if (hits.length && t - hits[hits.length - 1].t < 150) continue;
          if (yinNotes.some(n => n.ms >= o.minNoteMs && n.at + t0 >= t - 80 && n.at + t0 <= t + 220)) continue;   // one clear note: a picked note cut short, not a chop
          const i = frames.findIndex(fr => fr.now >= t + o.chopAt); if (i < 0) continue;
          const next = onsets.find(u => u > t + 150) || Infinity;
          // a chop dies at once: a third of a second on (or by the next stroke) little of it is left
          let peak = 0, left = Infinity; for (let j = Math.max(0, i - 4); j < frames.length && frames[j].now <= Math.min(t + 330, next - 40); j++) { peak = Math.max(peak, frames[j].rms); left = frames[j].rms; }
          if (!(left < peak * o.chopFall)) continue;
          const sum = {t, chroma: new Array(12).fill(0), bass: new Array(12).fill(0), bassPc: -1};
          for (let j = i; j < Math.min(frames.length, i + 3); j++) {
            const ch = ChordFinder.chroma(y0.subarray(frames[j].s, frames[j].s + N), sr, {...cOpts, a4: T.a4});
            for (let q = 0; q < 12; q++) { sum.chroma[q] += ch.chroma[q]; sum.bass[q] += ch.bass[q]; }
          }
          if (sum.chroma.filter(v => v > 0).length >= 3) hits.push(sum);
        }
        const groups = [];
        for (const h of hits) {
          const g = groups[groups.length - 1];
          if (g && h.t - g.last < 2600 && cos(h.chroma, g.chroma) >= o.chopAlike) { g.n++; g.last = h.t; for (let q = 0; q < 12; q++) { g.chroma[q] += h.chroma[q]; g.bass[q] += h.bass[q]; } }
          else groups.push({t: h.t, last: h.t, n: 1, chroma: h.chroma.slice(), bass: h.bass.slice(), bassPc: -1});
        }
        for (const g of groups) {
          if (g.n < 2) continue;
          const m = ChordFinder.match(g, {...cOpts, key: key || undefined});
          if (m[0] && m[0].score >= o.chopScore) kept.push({root: m[0].root, quality: m[0].quality, at: g.t - t0, ms: g.last - g.t + 300, share: 1, held: 3, fit: m[0].score, chop: true,
            alt: m[1] ? {root: m[1].root, quality: m[1].quality, margin: m[0].score - m[1].score} : null});
        }
        kept.sort((a, b) => a.at - b.at);
      }
      const merged = [];
      for (const c of kept) { const last = merged[merged.length - 1];
        if (last && last.root === c.root && last.quality === c.quality) last.ms = c.at + c.ms - last.at; else merged.push(c); }
      return merged;
    }
    const useNet = o.notes === 'net' && !!ChordFinder.DEFAULTS.net2 && cOpts.net2 !== null;
    const netNotes = useNet ? [] : null;
    let heardAll = null;                             // debug: every chord event of the last pass, before any is dropped
    let chords = await chordPass(null, netNotes);
    if (o.breathe) await o.breathe();

    // notes: the pitch tracker's wherever one voice sounded, or the spectrum agrees with it (a real mandolin's open strings
    // ring in sympathy under a line, so "two voices" alone does not make the tracker wrong); then the other notes inside
    // chords and double stops, from the spectrum or the network
    const inRange = n => n.midi >= R.lo && n.midi <= R.hi, over = (a, b) => Math.min(a.at + a.ms, b.at + b.ms) - Math.max(a.at, b.at);
    const pool = useNet ? netNotes : extra;
    const claimed = new Set();
    const mono = yinNotes.filter(n => {
      if (n.ms < o.minNoteMs || !inRange(n)) return false;
      if (share(n.at + t0, n.at + n.ms + t0, 2) < o.polyShare) return true;
      const v = o.notes !== 'yin' && pool.find(q => q.midi === n.midi && over(q, n) >= Math.min(n.ms, q.ms) * .5);
      if (!v) return false;
      if (!claimed.has(v) && v.at < n.at) { n.ms += n.at - v.at; n.at = v.at; }   // the spectrum heard it begin: the tracker joined late
      claimed.add(v); return true; });
    const more = (o.notes === 'yin' ? [] : pool).filter(n => n.ms >= (useNet ? o.minNoteMs : o.voiceMs) && inRange(n)
      && !mono.some(y => y.midi === n.midi && (Math.abs(y.at - n.at) <= 150 || over(y, n) > 0)) && (useNet || share(n.at + t0, n.at + n.ms + t0, 2) >= o.polyShare));
    const notes = [...mono, ...more].sort((a, b) => a.at - b.at || a.midi - b.midi);

    // the key: melody notes by how long each rang, and each chord's notes by how long the chord rang
    const keyOf = chs => {
      const kf = KeyFinder.create({halfLifeNotes: 4000}), ev = [], pcOf = n => (n.midi % 12 + 12) % 12;
      (o.keyFrom === 'mix' ? mono : notes).forEach(n => ev.push({at: n.at, pitchClass: pcOf(n), midi: n.midi, durationMs: Math.min(n.ms, o.keyCapMs)}));
      if (o.keyFrom === 'mix') {
        chs.forEach(c => { const iv = ChordFinder.QUALITIES[c.quality] || [0, 4, 7];
          iv.forEach(st => ev.push({at: c.at, pitchClass: (c.root + st) % 12, midi: 60, durationMs: Math.max(c.ms, 400) / iv.length})); });
        // double stops, and anything else with two notes sounding that was not named as a chord
        more.filter(n => !chs.some(c => n.at >= c.at - 150 && n.at <= c.at + c.ms)).forEach(n => ev.push({at: n.at, pitchClass: pcOf(n), midi: n.midi, durationMs: Math.min(n.ms, o.keyCapMs)}));
      }
      ev.sort((a, b) => a.at - b.at).forEach(e => kf.add(e));
      const r = kf.result();
      if (r.state === 'listening') return null;
      // home: a bare scale or a pentatonic line fits the key a fourth up, or its relative, nearly as well as its own. Among
      // the keys that fit about as well as the best, the one the take begins and (more) ends on is taken: its last note
      // or chord, its first. The key that fitted best is then the second one offered.
      const ranked = r.ranked.slice(); let moved = false;
      if (o.homeMargin > 0) {
        const minor = q => /^m(?!aj)/.test(q) || q === '°';
        const things = [...(o.keyFrom === 'mix' ? mono : notes).map(n => ({at: n.at, pc: pcOf(n), mode: null})), ...chs.map(c => ({at: c.at, pc: c.root, mode: minor(c.quality) ? 'minor' : 'major'}))].sort((a, b) => a.at - b.at);
        if (things.length > 1) {
          const first = things[0], last = things[things.length - 1], is = (q, t) => q.tonic === t.pc && (!t.mode || t.mode === q.mode);
          const score = q => (is(q, last) ? 2 : 0) + (is(q, first) ? 1 : 0);
          let best = 0; for (let i = 1; i < ranked.length && ranked[i].r >= ranked[0].r - o.homeMargin; i++) if (score(ranked[i]) > score(ranked[best])) best = i;
          if (best) { ranked.unshift(...ranked.splice(best, 1)); moved = true; }
        }
      }
      const k = ranked[0];
      return {tonic: k.tonic, mode: k.mode, label: k.label, sure: r.state === 'confident' && !moved, clear: r.home.clear && !moved, ranked: ranked.slice(0, 4).map(q => ({label: q.label, tonic: q.tonic, mode: q.mode, r: +q.r.toFixed(3)})),
        other: {tonic: r.home.other.tonic, mode: r.home.other.mode, label: r.home.other.label}};
    };
    let key = keyOf(chords);
    if (o.twoPass && key && chords.length) { chords = await chordPass({tonic: key.tonic, mode: key.mode}, null); key = keyOf(chords) || key; }
    return {key, chords, notes, secs: x.length / sr, ...(o.debug ? {debug: {events: heardAll, yin: yinNotes, spectrum: extra, frames: frames.map(f => f.nv), rises: rises.map(r => ({t: r.t - t0, up: r.up}))}} : {})};
  }
  return {read, voices, RANGE, DEFAULTS};
})();
if (typeof module !== 'undefined') module.exports = MemoRead;


/* ================================================================ Create: play an idea, keep it, and be told what is in it
   Ported from Fretloom's iPad Create page (pwa/src/create.js), drawn in Koa's look and made for the ukulele:
   every shape comes from Koa's own uke voicings (api.voicings), the neck is the four-string GCEA re-entrant uke,
   and the reading engines are steered for the uke's range (MemoRead's RANGE above). One layout for every width:
   the stage (the selected memo) and the rail (the shelf of memos and songs, and the circle of fifths), stacked on a narrow
   screen. Kept on this device in IndexedDB koa-memos:
     memos {id, blob, mime, secs, created, name, note, tags, song, capo, read}   songs {id, name, created, order, capo}
     read  {key: {tonic, mode, sure, alt}, chords: [{root, quality, alt}], notes: [midi]} or {failed: true} */
const h = (tag, attrs = {}, ...kids) => { const e = document.createElement(tag);
  for (const k in attrs) { const v = attrs[k]; if (k === 'on') for (const ev in v) e.addEventListener(ev, v[ev]); else if (k === 'html') e.innerHTML = v;
    else if (k === 'value') e.value = v; else if (v === true) e.setAttribute(k, ''); else if (v !== false && v != null) e.setAttribute(k, v); }
  for (const c of kids.flat()) if (c != null && c !== false && c !== '') e.append(c.nodeType ? c : document.createTextNode(c)); return e; };
const toast = msg => api && api.toast(msg);
const audio = () => api.snd.ensure();

// Fretloom's chord qualities (ChordFinder / Suggest) onto Koa's quality ids; a power chord takes the major shape
const QMAP = {'': 'maj', 'm': 'm', '7': '7', 'm7': 'm7', 'maj7': 'maj7', 'm7♭5': 'm7b5', '°': 'dim', 'sus2': 'sus2', 'sus4': 'sus4',
  'add9': 'add9', '7♭9': '7b9', '5': 'maj', '6': '6', 'm6': 'm6', '9': '9', 'm9': 'm9'};
const qidOf = q => QMAP[q] || (/^m(?!aj)/.test(q) ? 'm' : 'maj');
const MIN_NAMES = KeyFinder.MIN_NAMES;

const Create = (() => {
  const TAGS = ['melody', 'intro', 'verse', 'chorus', 'bridge'];
  const READ_SECS = 150;                             // a longer take is read on its first two and a half minutes
  const CAPOS = [0, 1, 2, 3, 4, 5, 6, 7];

  const DB = (() => {
    let dbp = null;
    const db = () => dbp || (dbp = new Promise((res, rej) => { try { const r = indexedDB.open('koa-memos', 1); setTimeout(() => rej(new Error('storage did not answer')), 2500);   // never leave the page blank
      r.onupgradeneeded = () => { r.result.createObjectStore('memos', {keyPath: 'id'}); r.result.createObjectStore('songs', {keyPath: 'id'}); };
      r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); } catch (e) { rej(e); } }).catch(e => { dbp = null; throw e; }));
    const tx = async (store, mode, fn) => { const d = await db(); return new Promise((res, rej) => { const t = d.transaction(store, mode), out = fn(t.objectStore(store));
      t.oncomplete = () => res(out && 'result' in out ? out.result : undefined); t.onerror = () => rej(t.error); t.onabort = () => rej(t.error); }); };
    const all = async store => { try { return (await tx(store, 'readonly', s => s.getAll())) || []; } catch (e) { return []; } };
    const put = async (store, x) => { try { await tx(store, 'readwrite', s => s.put(x)); return true; } catch (e) { return false; } };
    const del = async (store, id) => { try { await tx(store, 'readwrite', s => s.delete(id)); return true; } catch (e) { return false; } };
    return {memos: () => all('memos'), songs: () => all('songs'),
      saveMemo: m => put('memos', m), saveSong: s => put('songs', s), removeMemo: id => del('memos', id), removeSong: id => del('songs', id)};
  })();
  const newId = () => 'm' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
  let persistAsked = false;
  function persist() { if (persistAsked) return; persistAsked = true; try { navigator.storage && navigator.storage.persist && navigator.storage.persist(); } catch (e) {} }

  function when(t) {
    const d = new Date(t), now = new Date(), hm = d.toLocaleTimeString([], {hour: 'numeric', minute: '2-digit'});
    const day = Math.round((new Date(now.toDateString()) - new Date(d.toDateString())) / 864e5);
    return (day === 0 ? 'Today' : day === 1 ? 'Yesterday' : d.toLocaleDateString([], {month: 'short', day: 'numeric'})) + ' ' + hm;
  }
  const labelOf = m => m.name || when(m.created);
  const len = secs => { const s = Math.max(0, Math.round(secs || 0)); return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`; };
  const ext = mime => /mp4|aac|m4a/.test(mime || '') ? 'm4a' : /ogg/.test(mime || '') ? 'ogg' : /wav/.test(mime || '') ? 'wav' : 'webm';
  const fileSafe = s => String(s).replace(/[\\/:*?"<>|]+/g, '').trim().slice(0, 60) || 'memo';
  function songParts(song, memos) {
    const mine = memos.filter(m => m.song === song.id), byId = Object.fromEntries(mine.map(m => [m.id, m]));
    const listed = (song.order || []).filter(id => byId[id]).map(id => byId[id]);
    return [...listed, ...mine.filter(m => !listed.includes(m))];
  }
  const partsLine = parts => `${parts.length} part${parts.length === 1 ? '' : 's'} · ${len(parts.reduce((a, m) => a + (m.secs || 0), 0))}`;
  // a song saves out as numbered files, in order, tagged and named
  function filesOf(parts) {
    return parts.map((m, i) => new File([m.blob], `${String(i + 1).padStart(2, '0')} ${fileSafe([m.tags && m.tags[0], m.name].filter(Boolean).join(' - ') || when(m.created))}.${ext(m.mime)}`,
      {type: m.mime || m.blob.type || 'audio/mp4'}));
  }
  async function share(files, title) {
    try { if (navigator.canShare && navigator.canShare({files})) { await navigator.share({files, title}); return; } }
    catch (e) { if (e && e.name === 'AbortError') return; }
    files.forEach(f => { const a = h('a', {href: URL.createObjectURL(f), download: f.name}); document.body.append(a); a.click(); a.remove(); });
  }

  /* ---------------------------------------------------------------- playing: one memo, or a song's parts back to back */
  let sounding = null;
  function halt() { stopPlay(); if (Mic.ok) Mic.stop(); }
  function stopPlay() { if (sounding) { const a = sounding; sounding = null; a.stop(); } }
  function playMemo(m, onEnd = () => {}, onTime = null) {
    stopPlay(); const el = new Audio(URL.createObjectURL(m.blob));
    const total = () => m.secs || (isFinite(el.duration) ? el.duration : 0);
    const me = {stop() { el.pause(); URL.revokeObjectURL(el.src); onEnd(); }, seek(f) { const t = total(); if (t) try { el.currentTime = Math.max(0, Math.min(.98, f)) * t; } catch (e) {} }};
    if (onTime) { const tick = () => { if (sounding !== me) return; const t = total(); onTime(t ? el.currentTime / t : 0); requestAnimationFrame(tick); }; requestAnimationFrame(tick); }
    el.onended = () => { if (sounding === me) { sounding = null; URL.revokeObjectURL(el.src); onEnd(); } };
    el.play().catch(() => { if (sounding === me) { sounding = null; onEnd(); toast('Could not play.'); } });
    return sounding = me;
  }
  async function playParts(parts, {onPart = () => {}, onDone = () => {}} = {}) {
    stopPlay(); const ctx = audio(); let stopped = false; const srcs = [], timers = [];
    const me = {stop() { if (stopped) return; stopped = true; srcs.forEach(s => { try { s.stop(); } catch (e) {} }); timers.forEach(clearTimeout); onDone(); }};
    sounding = me;
    const bufs = [];
    for (const m of parts) { try { bufs.push(await ctx.decodeAudioData(await m.blob.arrayBuffer())); } catch (e) { bufs.push(null); } }
    if (stopped) return me;
    const lost = bufs.filter(x => !x).length;
    if (lost) toast(lost === bufs.length ? 'Could not play.' : `${lost} skipped.`);
    let t = ctx.currentTime + .08;
    bufs.forEach((b, i) => { if (!b) return; const s = ctx.createBufferSource(); s.buffer = b; s.connect(api.snd.dest || ctx.destination); s.start(t); srcs.push(s);
      timers.push(setTimeout(() => !stopped && onPart(i), Math.max(0, (t - ctx.currentTime) * 1000))); t += b.duration; });
    timers.push(setTimeout(() => { if (sounding === me) sounding = null; if (!stopped) { stopped = true; onDone(); } }, Math.max(0, (t - ctx.currentTime) * 1000) + 60));
    return me;
  }

  /* ---------------------------------------------------------------- reading */
  const reading = new Set();
  let queue = Promise.resolve(), redrawPage = () => {};
  async function samplesOf(m) {
    const data = await m.blob.arrayBuffer(), OC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
    let buf;
    try { buf = await new OC(1, 1, 48000).decodeAudioData(data.slice(0)); } catch (e) { buf = await audio().decodeAudioData(data); }
    const n = Math.min(buf.length, Math.round(buf.sampleRate * READ_SECS)), x = new Float32Array(n), ch = buf.numberOfChannels;
    for (let c = 0; c < ch; c++) { const d = buf.getChannelData(c); for (let i = 0; i < n; i++) x[i] += d[i] / ch; }
    return {x, sr: buf.sampleRate};
  }
  function readOf(r) {
    const alt = r.key && !r.key.sure && r.key.ranked[1] ? {tonic: r.key.ranked[1].tonic, mode: r.key.ranked[1].mode} : null;
    return {key: r.key ? {tonic: r.key.tonic, mode: r.key.mode, sure: r.key.sure, alt} : null,
      chords: r.chords.slice(0, 24).map(c => ({root: c.root, quality: c.quality, alt: c.alt && c.alt.margin < .04 ? {root: c.alt.root, quality: c.alt.quality} : null})),
      notes: r.notes.slice(0, 240).map(n => n.midi)};
  }
  function readMemo(m) {
    reading.add(m.id);
    queue = queue.then(async () => {
      try { const {x, sr} = await samplesOf(m); m.read = readOf(await MemoRead.read(x, sr, {breathe: () => new Promise(r => setTimeout(r, 0))})); }
      catch (e) { m.read = {failed: true}; }
      reading.delete(m.id);
      await DB.saveMemo(m); redrawPage(m);
    });
    return queue;
  }
  async function keepTake(took, songId = null) {
    if (!took || !took.blob || !took.blob.size || took.secs < .3) return null;
    const m = {id: newId(), blob: took.blob, mime: took.blob.type, secs: took.secs, created: Date.now(), name: '', note: '', tags: [], song: songId, capo: 0, read: null};
    if (!(await DB.saveMemo(m))) { toast('Could not save.'); return null; }
    persist();
    if (songId) { const song = (await DB.songs()).find(s => s.id === songId); if (song) { song.order = [...(song.order || []), m.id]; await DB.saveSong(song); } else { m.song = null; await DB.saveMemo(m); } }
    Object.assign(sel, {memo: m.id, chord: null, alt: false});
    readMemo(m); redrawPage(null);
    return m;
  }

  /* ---------------------------------------------------------------- names: spelled the way the memo's key spells them */
  const minorish = q => /^m(?!aj)/.test(q) || q === '°';
  const keyOf = k => k ? Suggest.keyOf(k.tonic, k.mode) : null;
  const keyOfRead = r => r && r.key ? keyOf(r.key) : null;
  const homeOf = (c, K) => K || Suggest.keyOf(c.root, minorish(c.quality) ? 'minor' : 'major');
  const chordLabel = (c, K) => Suggest.describe(homeOf(c, K), c).name;
  const same = (a, b) => a && b && a.root === b.root && a.quality === b.quality;
  const shapeOf = (pc, q) => api.voicings(pc, qidOf(q))[0] || null;
  function nextThree(c, K) {
    const key = homeOf(c, K), out = Suggest.nextMoves(key, c, {limit: 3}), own = Suggest.safe(key);
    for (const i of [0, 4, 3, 5, 1, 2]) { const s = own[i]; if (out.length >= 3) break; if (s && shapeOf(s.root, s.quality) && !same(s, c) && !out.some(x => same(x, s))) out.push(s); }
    return out.slice(0, 3);
  }

  // a small menu under a button: a list of choices; tapping outside closes it
  function menu(label, fill, cls = '') {
    const wrap = h('span', {class: 'cr-menu ' + cls}), btn = h('button', {class: 'cr-menubtn', type: 'button', 'aria-haspopup': 'true'}, label);
    const panel = h('div', {class: 'cr-menupanel', hidden: true});
    const close = () => { panel.hidden = true; document.removeEventListener('pointerdown', away, true); };
    const away = e => { if (!wrap.contains(e.target)) close(); };
    btn.addEventListener('click', () => { if (!panel.hidden) return close(); panel.replaceChildren(fill(close)); panel.hidden = false; document.addEventListener('pointerdown', away, true); });
    wrap.append(btn, panel); return wrap;
  }
  function picker(cls, aria, options, value, onPick) {
    const s = h('select', {class: 'cr-select ' + cls, 'aria-label': aria}, options.map(([v, t]) => h('option', {value: String(v)}, t)));
    s.value = String(value); s.addEventListener('change', () => onPick(options.find(o => String(o[0]) === s.value)[0])); return s;
  }

  /* ---------------------------------------------------------------- a chord's uke shape, with the capo: the shape under the fingers, sounding as heard */
  function chordFace(c, K, capo, {sub = '', alt = false} = {}) {
    const pc = (c.root - capo + 12) % 12, sh = shapeOf(pc, c.quality), name = chordLabel(c, K);
    if (!sh) return h('div', {class: 'cr-card cr-noshape'}, h('b', {}, name));
    const shapeName = capo ? (minorish(c.quality) ? MIN_NAMES : api.KEYS)[pc] + (c.quality === '' ? '' : c.quality) + ' shape' : '';
    const card = h('button', {class: 'cr-card' + (alt ? ' alt' : ''), type: 'button', 'aria-label': name},
      h('b', {}, name), h('small', {}, [sub, shapeName].filter(Boolean).join(' · ') || ' '),
      h('span', {class: 'cr-box', html: api.diagramSVG(sh, {root: pc, mini: true, cls: '', label: name})}));
    card.dataset.frets = sh.f.join(','); card.dataset.chord = `${c.root}:${c.quality}`;
    card.addEventListener('click', () => api.snd.strum(sh.f.map(x => x + capo)));
    return card;
  }

  // the circle of fifths lit for the key, the heard chords ruled in gold
  function wheelSVG(K, heard, cur, needle, rs = 10) {
    const own = Suggest.safe(K), mark = new Set(heard.map(cpCell).filter(c => c && !c.dim).map(c => `${c.ring}:${c.i}`));
    const at = cpCell(cur), o = [`<circle cx="220" cy="220" r="${CP_R.out + 6}" fill="none" stroke="var(--cp-rule)"/>`];
    for (let i = 0; i < 12; i++) {
      const a0 = i * 30 - 15, a1 = i * 30 + 15;
      for (const [ring, r0, r1, chord] of [['out', CP_R.mid, CP_R.out, {root: CP_COF[i], quality: ''}], ['inn', CP_R.inn, CP_R.mid, {root: (CP_COF[i] + 9) % 12, quality: 'm'}]]) {
        const inKey = own.slice(0, 7).some(x => cpSame(x, chord)), m = mark.has(`${ring}:${i}`), isCur = at && !at.dim && at.ring === ring && at.i === i;
        const d = inKey || m ? Suggest.describe(K, chord) : {name: ring === 'out' ? api.KEYS[chord.root] : MIN_NAMES[chord.root] + 'm', roman: ''};
        const home = chord.root === K.tonic && (K.mode === 'minor') === (ring === 'inn'), [tx, ty] = cpPolar((r0 + r1) / 2, i * 30);
        o.push(`<g class="cp-cell${m ? ' heard' : ''}" data-root="${chord.root}" data-q="${chord.quality}" role="button" tabindex="0" aria-label="${d.name}${d.roman ? ', ' + d.roman : ''}${m ? ', heard' : ''}">`
          + `<path d="${cpSector(r0, r1, a0, a1)}" fill="${inKey ? 'var(--cp-wedge)' : 'transparent'}" stroke="${isCur ? 'var(--cp-ink)' : 'var(--cp-rule)'}" stroke-width="${isCur ? 3 : 1}"/>`
          + (m ? `<path d="${cpArc(ring === 'out' ? r1 - 3.5 : r0 + 3.5, a0 + 3, a1 - 3)}" fill="none" stroke="var(--sun)" stroke-width="5" stroke-linecap="round"/>` : '')
          + `<text x="${tx}" y="${ty + 2}" text-anchor="middle" font-size="${ring === 'out' ? (d.name.length > 2 ? 17 : 20) : (d.name.length > 3 ? 13 : 15)}" font-weight="800" fill="${inKey || isCur || m ? 'var(--cp-ink)' : 'var(--cp-mute)'}"${home ? ' text-decoration="underline"' : ''} style="font-family:var(--display)">${d.name}</text>`
          + (d.roman ? `<text x="${tx}" y="${ty + (ring === 'out' ? 17 : 14)}" text-anchor="middle" font-size="${ring === 'out' ? rs : Math.min(rs, 11)}" font-weight="800" fill="${inKey ? 'var(--cp-roman)' : 'var(--cp-mute)'}">${d.roman}</text>` : '') + '</g>');
      }
    }
    o.push(`<circle cx="220" cy="220" r="${CP_R.hub}" fill="var(--cp-hub)" stroke="var(--cp-rule)"/>`);
    if (at) o.push(`<g class="cp-needle" style="transform:rotate(${needle}deg)"><path d="${cpArc(CP_R.hub - 4, -16, 16)}" fill="none" stroke="var(--coral)" stroke-width="6" stroke-linecap="round"/><path d="M211 ${220 - CP_R.hub + 1} L220 ${220 - CP_R.inn + 1} L229 ${220 - CP_R.hub + 1}Z" fill="var(--coral)"/></g>`);
    const cd = Suggest.describe(K, cur);
    o.push(`<text x="220" y="186" text-anchor="middle" font-size="13" font-weight="800" fill="var(--cp-mute)">${K.label}</text>`,
      `<text x="220" y="234" text-anchor="middle" font-size="40" font-weight="800" fill="var(--cp-ink)" style="font-family:var(--display)">${cd.name}</text>`,
      `<text x="220" y="262" text-anchor="middle" font-size="14" font-weight="800" fill="var(--cp-roman)">${cd.roman}</text>`);
    return o.join('');
  }

  function notesLine(r) {
    if (!r || r.failed || !r.notes.length) return '';
    const K = keyOfRead(r) || Suggest.keyOf(0, 'major'), out = [];
    for (const mdi of r.notes) { const n = KeyFinder.spell((mdi % 12 + 12) % 12, K); if (out[out.length - 1] !== n) out.push(n); }
    return out.slice(0, 64).join(' ') + (out.length > 64 ? ' …' : '');
  }
  // the notes heard on the uke's neck: each pitch where it lies nearest the nut at or above the capo, the key note gold
  function noteNeck(midis, K, capo) {
    const marks = [], placed = new Set();
    for (const mdi of [...new Set(midis)].sort((a, b) => a - b)) {
      let best = null;
      api.STRINGS.forEach((s, i) => { const f = mdi - s.midi; if (f >= capo && f <= 15 && (!best || f < best.f)) best = {s: i, f}; });
      if (!best || placed.has(best.s + ':' + best.f)) continue; placed.add(best.s + ':' + best.f);
      const pc = (mdi % 12 + 12) % 12, home = pc === K.tonic;
      marks.push({s: best.s, f: best.f, fill: home ? '#ffc857' : '#2ec4b6', ink: home ? '#3b1f2b' : '#06302b', text: KeyFinder.spell(pc, K), ring: home});
    }
    if (capo) for (let s = 0; s < 4; s++) if (!placed.has(s + ':' + capo)) marks.push({s, f: capo, fill: '#3b1f2b', r: 9, dim: true});
    return api.boardSVG(marks, {frets: 15, label: 'The notes heard, on the neck'});
  }

  /* ---------------------------------------------------------------- the page */
  const sel = {memo: null, chord: null, alt: false, needle: 0};
  let now = null, padUI = {sync() {}, time() {}, part() {}};
  const open = {song: null};
  const take = {on: false, t0: 0, song: null, tick: 0};
  let gen = 0;
  const PLAY = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M8 5.5v13l11-6.5z" fill="currentColor"/></svg>',
    STOP = '<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="7" y="7" width="10" height="10" rx="1.5" fill="currentColor"/></svg>';

  function view(root) {
    const box = h('div', {class: 'cr'}); root.append(box);
    const me = ++gen, alive = () => me === gen && box.isConnected;

    const draw = async () => {
      const [memos, songs] = await Promise.all([DB.memos(), DB.songs()]);
      if (!alive()) return;
      const song = open.song && songs.find(s => s.id === open.song);
      if (!song) open.song = null;
      padDraw(memos, songs, song);
    };
    redrawPage = () => { if (alive()) draw(); };

    function recorder(song) {
      const songId = song ? song.id : null, mine = take.on && take.song === songId;
      const time = h('span', {class: 'cr-time'}, mine ? len((performance.now() - take.t0) / 1000) : ''), msg = h('span', {class: 'cr-msg'});
      const btn = h('button', {class: 'cr-rec' + (mine ? ' on' : ''), 'aria-pressed': mine ? 'true' : 'false', disabled: take.on && !mine}, h('i', {class: 'cr-dot'}), h('span', {}, mine ? 'Stop' : 'Record'));
      btn.addEventListener('click', async () => {
        if (Mic.recording) { btn.disabled = true; Mic.stopRecording(); return; }
        msg.textContent = ''; stopPlay(); btn.disabled = true;
        const ok = await Mic.start(); btn.disabled = false;
        if (!ok) { toast('No microphone.'); return; }
        if (!alive()) { Mic.stop(); return; }
        const done = took => { Mic.stop(); take.on = false; clearInterval(take.tick); redrawPage(null); keepTake(took, songId); };
        if (!Mic.record(done)) { Mic.stop(); toast('Recording is not available here.'); return; }
        take.on = true; take.t0 = performance.now(); take.song = songId;
        take.tick = setInterval(() => { const t = document.querySelector('.cr-rec.on ~ .cr-time'); if (t) t.textContent = len((performance.now() - take.t0) / 1000); }, 250);
        redrawPage(null);
      });
      return h('div', {class: 'cr-recbox'}, btn, time, msg);
    }

    async function moveMemo(m, songs, id) {
      const from = songs.find(s => s.id === m.song), to = songs.find(s => s.id === id);
      if (from) { from.order = (from.order || []).filter(x => x !== m.id); await DB.saveSong(from); }
      m.song = to ? to.id : null; if (to) { to.order = [...(to.order || []).filter(x => x !== m.id), m.id]; await DB.saveSong(to); }
      if (!(await DB.saveMemo(m))) toast('Could not save.');
      draw();
    }

    function dragOrder(list, onOrder) {
      list.addEventListener('pointerdown', e => {
        const grip = e.target.closest('.cr-grip'); if (!grip) return;
        const item = grip.closest('.cr-item'); e.preventDefault(); try { grip.setPointerCapture(e.pointerId); } catch (err) {}
        item.classList.add('dragging');
        const move = ev => {
          const items = [...list.children].filter(x => x !== item);
          const after = items.find(x => { const r = x.getBoundingClientRect(); return ev.clientY < r.top + r.height / 2; });
          if (after) { if (item.nextSibling !== after) list.insertBefore(item, after); } else if (list.lastChild !== item) list.append(item);
        };
        const up = () => { window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up); window.removeEventListener('pointercancel', up);
          item.classList.remove('dragging'); onOrder([...list.querySelectorAll('.cr-item')].map(r => r.dataset.id)); };
        window.addEventListener('pointermove', move); window.addEventListener('pointerup', up); window.addEventListener('pointercancel', up);
      });
    }

    function padDraw(memos, songs, song) {
      const was = document.activeElement, typing = was && box.contains(was) && was.matches('input') ? {cls: was.className.split(' ').pop(), v: was.value, id: sel.memo} : null;
      const loose = memos.filter(x => !x.song || !songs.some(s => s.id === x.song)).sort((a, b) => b.created - a.created);
      const parts = song ? songParts(song, memos) : null, list = song ? parts : loose;
      let m = list.find(x => x.id === sel.memo) || list[0] || null, cx = null;
      if ((m ? m.id : null) !== sel.memo) Object.assign(sel, {memo: m ? m.id : null, chord: null, alt: false});
      const stage = h('div', {class: 'cr-stage koa'}), shelfEl = h('section', {class: 'cr-panel cr-shelf glass'}), wheelEl = h('section', {class: 'cr-panel cr-wheelp glass'});
      const dial = h('div', {class: 'cr-wheel', html: '<svg class="cp-dial" viewBox="0 0 440 440" role="img" aria-label="The circle of fifths"></svg>'}).firstChild;
      const save = async x => { if (!(await DB.saveMemo(x))) toast('Could not save.'); };
      const chordOf = c => ({root: c.root, quality: c.quality});
      const choose = id => { const x = list.find(y => y.id === id); if (!x || x === m) return; m = x; Object.assign(sel, {memo: m.id, chord: null, alt: false}); fillStage(); padUI.sync(); };
      const pickChord = (c, hear) => { sel.chord = chordOf(c); paintChord(hear); };
      const label = t => h('div', {class: 'label'}, t);

      const row = x => { const k = reading.has(x.id) ? 'reading' : x.read && !x.read.failed && x.read.key ? keyOf(x.read.key).label : '';
        const e = h('div', {class: 'cr-item', 'data-id': x.id, role: 'button', tabindex: '0', 'aria-label': labelOf(x)},
          song ? h('span', {class: 'cr-grip', 'aria-label': 'Drag to reorder'}, '≡') : '', h('b', {class: 'cr-name'}, labelOf(x)),
          h('span', {class: 'cr-tags'}, (x.tags || []).slice(0, 1).map(t => h('i', {}, t))), h('span', {class: 'cr-rowkey'}, k), h('span', {class: 'cr-len'}, len(x.secs)));
        e.addEventListener('click', ev => { if (!ev.target.closest('.cr-grip')) choose(x.id); });
        e.addEventListener('keydown', ev => { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); choose(x.id); } });
        return e; };
      const rowFresh = x => { const e = shelfEl.querySelector(`.cr-item[data-id="${x.id}"]`); if (e) { e.replaceWith(row(x)); padUI.sync(); } };

      function fillStage() {
        const r = m && m.read && !m.read.failed ? m.read : null, k = r && r.key ? (sel.alt && r.key.alt ? r.key.alt : r.key) : {tonic: 0, mode: 'major'};
        const K = r && r.key ? keyOf(k) : null, Kw = K || keyOf(k), capo = song ? (song.capo || 0) : m ? (m.capo || 0) : 0, heard = r ? r.chords : [];
        cx = {K, Kw, k, capo, heard};
        if (!sel.chord) sel.chord = heard[0] ? chordOf(heard[0]) : {root: Kw.tonic, quality: Kw.mode === 'minor' ? 'm' : ''};
        const go = h('section', {class: 'cr-panel cr-gop'}, label('Next'), h('div', {class: 'cr-go'}));
        wheelEl.dataset.key = `${k.tonic}:${k.mode}`;
        wheelEl.replaceChildren(h('div', {class: 'cr-wheelhead'}, label('Circle of fifths'),
          h('button', {class: 'btn small alt cr-toscales', on: {click: () => api.go('scales', {key: k.tonic, scale: k.mode === 'minor' ? 'Natural minor' : 'Major'})}}, 'Scales in this key')), dial.parentNode);
        if (!m) { stage.className = 'cr-stage koa none'; delete stage.dataset.id; stage.replaceChildren(recorder(song), go); paintChord(false); return; }

        const play = h('button', {class: 'cr-play cr-stplay', 'aria-label': 'Play', html: PLAY, on: {click: () => {
          if (now && !now.parts && now.id === m.id) { stopPlay(); return; }
          const id = m.id; playMemo(m, () => { now = null; padUI.sync(); }, f => padUI.time(id, f)); now = {id}; padUI.sync(); }}});
        const nameIn = h('input', {class: 'cr-in cr-namein', value: m.name || '', placeholder: when(m.created), 'aria-label': 'Name'});
        nameIn.addEventListener('change', async () => { m.name = nameIn.value.trim(); await save(m); rowFresh(m); });
        const pos = h('div', {class: 'cr-pos'}, h('i'));
        pos.addEventListener('click', e => { if (now && !now.parts && now.id === m.id && sounding && sounding.seek) { const b = pos.getBoundingClientRect(); sounding.seek((e.clientX - b.left) / b.width); } });
        const keys = h('div', {class: 'cr-keys'});
        if (reading.has(m.id)) keys.append(h('span', {class: 'cr-wait'}, 'reading'));
        else if (m.read && m.read.failed) keys.append(h('span', {class: 'cr-wait'}, 'Could not be read.'));
        else if (r && r.key) {
          const kb = (kk, alt) => h('button', {class: 'cr-key' + (alt ? ' alt' : ''), 'data-key': `${kk.tonic}:${kk.mode}`, 'aria-pressed': alt === sel.alt ? 'true' : 'false',
            on: {click: () => { if (sel.alt !== alt) { sel.alt = alt; sel.chord = null; fillStage(); padUI.sync(); } }}}, keyOf(kk).label);
          keys.append(kb(r.key, false)); if (r.key.alt) keys.append(h('span', {class: 'cr-or'}, 'or'), kb(r.key.alt, true));
        }

        const own = h('input', {class: 'cr-in cr-own', placeholder: 'tag', 'aria-label': 'Your own tag'}), tagBtns = h('div', {class: 'cr-tagpick'});
        const drawTags = () => tagBtns.replaceChildren(...[...TAGS, ...(m.tags || []).filter(t => !TAGS.includes(t))].map(t => h('button', {'data-tag': t,
          'aria-pressed': (m.tags || []).includes(t) ? 'true' : 'false', on: {click: async () => { const has = (m.tags || []).includes(t);
            m.tags = has ? m.tags.filter(x => x !== t) : [...(m.tags || []), t]; await save(m); drawTags(); rowFresh(m); }}}, t)), own);
        own.addEventListener('change', async () => { const t = own.value.trim().toLowerCase(); if (!t) return; if (!(m.tags || []).includes(t)) m.tags = [...(m.tags || []), t];
          own.value = ''; await save(m); drawTags(); rowFresh(m); });
        drawTags();
        const noteIn = h('input', {class: 'cr-in cr-notein', value: m.note || '', 'aria-label': 'Note'});
        noteIn.addEventListener('change', async () => { m.note = noteIn.value.trim(); await save(m); });
        const capos = song ? null : h('div', {class: 'cr-capos', role: 'group', 'aria-label': 'Capo'}, CAPOS.map(n => h('button', {'data-v': n, 'aria-pressed': n === capo ? 'true' : 'false',
          on: {click: async () => { if (n === (m.capo || 0)) return; m.capo = n; await save(m); fillStage(); padUI.sync(); }}}, String(n))));
        const where = songs.length ? picker('cr-where', 'Song', [['', 'Loose'], ...songs.map(s => [s.id, s.name])], m.song && songs.some(s => s.id === m.song) ? m.song : '', id => moveMemo(m, songs, id)) : null;
        const more = menu('⋯', close => {
          let armed = false;
          const del = h('button', {class: 'cr-del', on: {click: async () => {
            if (!armed) { armed = true; del.textContent = 'Tap again'; del.classList.add('armed'); return; }
            close(); stopPlay(); await DB.removeMemo(m.id); if (song) { song.order = (song.order || []).filter(x => x !== m.id); await DB.saveSong(song); } draw(); }}}, 'Delete');
          return h('div', {class: 'cr-list'},
            h('button', {on: {click: () => { close(); readMemo(m); draw(); }}}, 'Read again'),
            h('button', {on: {click: async () => { close();
              const c = {...m, id: newId(), created: Date.now()};
              if (!(await DB.saveMemo(c))) { toast('Could not save.'); return; }
              if (song) { const ids = parts.map(p => p.id); ids.splice(ids.indexOf(m.id) + 1, 0, c.id); song.order = ids; await DB.saveSong(song); }
              draw(); }}}, 'Copy'),
            h('button', {on: {click: () => { close(); share(filesOf([m]), labelOf(m)); }}}, 'Save to Files'), del);
        }, 'cr-stmore');
        const field = (cls, lab, ...kids) => h('div', {class: 'cr-field ' + cls}, label(lab), ...kids);

        const strip = h('div', {class: 'cr-strip'}, heard.map(c => { const card = chordFace(c, K, capo, {sub: K ? Suggest.describe(K, c).roman : '', alt: !!c.alt});
          card.classList.add('cr-hc'); card.dataset.chord = `${c.root}:${c.quality}`;
          card.addEventListener('click', () => pickChord(c, false)); return card; }));
        const notes = notesLine(r);
        stage.className = 'cr-stage koa' + (song ? ' part' : ''); stage.dataset.id = m.id;
        stage.replaceChildren(
          h('div', {class: 'cr-sthead'}, play, h('div', {class: 'cr-stmid'}, nameIn,
            h('div', {class: 'cr-posrow'}, pos, h('span', {class: 'cr-len'}, len(m.secs)), h('span', {class: 'cr-capotag'}, capo ? `capo ${capo}` : ''))), keys),
          h('div', {class: 'cr-fields'}, field('cr-ftags', 'Tags', tagBtns), capos ? field('cr-fcapo', 'Capo', capos) : '', field('cr-fnote', 'Note', noteIn),
            h('div', {class: 'cr-field cr-fsong'}, where ? label('Song') : '', h('div', {class: 'cr-songrow'}, where || '', more))),
          heard.length ? h('section', {class: 'cr-panel cr-heard'}, label('Chords heard'), strip) : '',
          notes ? h('section', {class: 'cr-panel cr-notesp'}, label('Notes heard'), h('div', {class: 'cr-noteline'}, notes),
            h('div', {class: 'cr-neck sand', html: noteNeck(r.notes, keyOfRead(r) || Kw, capo)})) : '',
          go);
        stage.querySelectorAll('.cr-neck .nt').forEach(g => g.addEventListener('pointerdown', () => api.snd.pluck(+g.dataset.m, 0, .8)));
        paintChord(false);
      }

      function paintChord(hear) {
        const {Kw, capo, heard} = cx, c = sel.chord, id = `${c.root}:${c.quality}`;
        stage.querySelectorAll('.cr-hc').forEach(e => e.classList.toggle('sel', e.dataset.chord === id));
        const card = chordFace(c, Kw, capo, {sub: Suggest.describe(Kw, c).roman}), unsure = heard.find(x => same(x, c) && x.alt);
        const next = nextThree(c, Kw).map(n => { const e = chordFace(n, Kw, capo, {sub: n.roman}); e.classList.add('cr-nx'); e.addEventListener('click', () => pickChord(n, false)); return e; });
        const goEl = stage.querySelector('.cr-go');
        if (goEl) goEl.replaceChildren(
          h('div', {class: 'cr-selcard'}, card, unsure ? h('button', {class: 'btn small ghost cr-alt', on: {click: () => pickChord(unsure.alt, true)}}, `or ${chordLabel(unsure.alt, Kw)}`) : ''),
          h('span', {class: 'cr-arrow', 'aria-hidden': 'true'}, '›'), h('div', {class: 'cr-next'}, next));
        const at = cpCell(c); if (at) sel.needle += ((at.i * 30 - sel.needle) % 360 + 540) % 360 - 180;
        dial.innerHTML = wheelSVG(Kw, heard, c, sel.needle, 12);
        if (hear && card.dataset.frets) card.click();
      }
      const cell = e => { const g = e.target.closest('.cp-cell'); if (g) pickChord({root: +g.dataset.root, quality: g.dataset.q}, true); return g; };
      dial.addEventListener('click', cell);
      dial.addEventListener('keydown', e => { if ((e.key === 'Enter' || e.key === ' ') && cell(e)) e.preventDefault(); });

      function fillShelf() {
        if (!song) {
          const newSong = h('button', {class: 'btn small cr-newsong', on: {click: async () => {
            const s = {id: newId(), name: `Song ${songs.length + 1}`, created: Date.now(), order: [], capo: 0};
            if (await DB.saveSong(s)) { open.song = s.id; draw(); } else toast('Could not save.'); }}}, 'New song');
          const cards = songs.slice().sort((a, b) => b.created - a.created).map(s => h('button', {class: 'cr-song', 'data-id': s.id, on: {click: () => { stopPlay(); open.song = s.id; draw(); }}},
            h('b', {}, s.name), h('span', {}, partsLine(songParts(s, memos)))));
          shelfEl.replaceChildren(label('Memos'), m ? recorder(null) : '', h('div', {class: 'cr-list cr-loose'}, loose.length ? loose.map(row) : h('div', {class: 'cr-empty'}, 'None yet')),
            h('div', {class: 'cr-head'}, label('Songs'), newSong), h('div', {class: 'cr-songs'}, cards));
          return;
        }
        const nameIn = h('input', {class: 'cr-in cr-songname', value: song.name, 'aria-label': 'Song name'});
        nameIn.addEventListener('change', async () => { song.name = nameIn.value.trim() || song.name; nameIn.value = song.name; await DB.saveSong(song); });
        const back = h('button', {class: 'cr-back', 'aria-label': 'Back to the memos', on: {click: () => { stopPlay(); open.song = null; draw(); }}}, '‹');
        const capos = h('div', {class: 'cr-capos', role: 'group', 'aria-label': 'Capo'}, CAPOS.map(n => h('button', {'data-v': n, 'aria-pressed': n === (song.capo || 0) ? 'true' : 'false',
          on: {click: async () => { song.capo = n; await DB.saveSong(song); draw(); }}}, String(n))));
        const listEl = h('div', {class: 'cr-list cr-parts'}, parts.map(row));
        const inOrder = () => [...listEl.querySelectorAll('.cr-item')].map(e => parts.find(p => p.id === e.dataset.id)).filter(Boolean);
        dragOrder(listEl, async order => { song.order = order; await DB.saveSong(song); parts.sort((a, b) => order.indexOf(a.id) - order.indexOf(b.id)); });
        const playAll = h('button', {class: 'btn small cr-playall', on: {click: () => {
          if (now && now.parts) { stopPlay(); return; }
          const seq = inOrder();
          playParts(seq, {onPart: i => { if (now && now.parts) { now.id = seq[i].id; padUI.part(seq[i].id); } }, onDone: () => { now = null; padUI.sync(); }});
          now = {parts: true, id: null}; padUI.sync(); }}}, 'Play all');
        const add = loose.length ? menu('Add a memo', close => h('div', {class: 'cr-list'}, loose.map(x => h('button', {on: {click: async () => {
          close(); x.song = song.id; song.order = [...parts.map(p => p.id), x.id]; await DB.saveMemo(x); await DB.saveSong(song); sel.memo = x.id; draw(); }}}, `${labelOf(x)} · ${len(x.secs)}`))), 'cr-addloose') : '';
        const smenu = menu('⋯', close => { let armed = false;
          const del = h('button', {class: 'cr-del', on: {click: async () => {
            if (!armed) { armed = true; del.textContent = 'Tap again'; del.classList.add('armed'); return; }
            close(); stopPlay(); for (const x of parts) { x.song = null; await DB.saveMemo(x); }
            await DB.removeSong(song.id); open.song = null; draw(); }}}, 'Delete song');
          return h('div', {class: 'cr-list'}, del); }, 'cr-songmenu');
        shelfEl.replaceChildren(h('div', {class: 'cr-songtop'}, back, nameIn, smenu),
          h('div', {class: 'cr-field cr-fcapo'}, label('Capo'), capos, h('span', {class: 'cr-sum'}, partsLine(parts))),
          m ? recorder(song) : '', listEl,
          h('div', {class: 'cr-actions'}, parts.length ? playAll : '', parts.length ? h('button', {class: 'btn small ghost cr-share', on: {click: () => share(filesOf(inOrder()), song.name)}}, 'Save to Files') : '', add));
      }

      padUI = {
        sync() {
          box.querySelectorAll('.cr-item').forEach(e => { e.classList.toggle('on', e.dataset.id === sel.memo); e.classList.toggle('playing', !!now && now.id === e.dataset.id); });
          const on = !!now && !now.parts && !!m && now.id === m.id, p = stage.querySelector('.cr-stplay'), line = stage.querySelector('.cr-pos i');
          if (p) { p.classList.toggle('on', on); p.innerHTML = on ? STOP : PLAY; p.setAttribute('aria-label', on ? 'Stop' : 'Play'); }
          if (line && !on) line.style.width = '0';
          const all = box.querySelector('.cr-playall'), going = !!now && !!now.parts;
          if (all) { all.classList.toggle('on', going); all.textContent = going ? 'Stop' : 'Play all'; }
        },
        time(id, f) { const line = stage.dataset.id === id && stage.querySelector('.cr-pos i'); if (line) line.style.width = (Math.max(0, Math.min(1, f)) * 100).toFixed(1) + '%'; },
        part(id) { choose(id); padUI.sync(); },
      };
      box.replaceChildren(stage, h('div', {class: 'cr-rail'}, shelfEl, wheelEl));
      fillShelf(); fillStage(); padUI.sync();
      if (typing && typing.id === sel.memo) { const e = box.querySelector('input.' + typing.cls); if (e) { e.value = typing.v; e.focus(); } }
    }

    return draw();
  }

  // leaving the page: what plays stops and the microphone closes (a take in progress is kept: the recorder saves it)
  function leave() { gen++; halt(); }
  return {view, leave};
})();

window.KoaCreate = {view(el, a) { api = a; return Create.view(el); }, leave() { Create.leave(); }};

})();
