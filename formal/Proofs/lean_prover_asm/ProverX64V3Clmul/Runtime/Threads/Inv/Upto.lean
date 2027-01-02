import ProverX64V3Clmul.Runtime.Threads.Inv.Shape

/-!
# WINDOW's `upto`, `Atomic`'s half: from the invariant's frame and the steps' reads

Up to thread 0's first arrival at `out`, every state of the run is one of the invariant's (`Gen.inv_upto`). There a
move that is not thread `i`'s leaves thread `i`'s view of the bytes `Fr` (its private bytes, and its claim's when it
runs one: `Gen.step_keep`, `Gen.flush_keep`), and keeps its ghost phase (`Gen.inv_move_w`), so over a window in which
thread `i` does not step, from the invariant's witnesses at the window's start (`fr_window`). So, for an instance
whose steps that read in several pieces read only `Fr`'s bytes, whose library calls write only them, and whose steps
read no other thread's private byte and no output of a claim they do not run (`AtomFacts`, at a phase and in a
claim), each step before `out` meets `Atomic`'s clause (`atomicAt_upto`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {C : Gen.Cls MachineState} {P : Gen.Site}

/-- **The bytes a thread may read in several pieces**: its private bytes (its thread pointer `tb`), the bytes it
holds (`H`), and its claim's when its ghost phase `p` is one. -/
def Fr (C : Gen.Cls MachineState) (P : Gen.Site) (tb : BitVec 64) (p : Gen.Ph) (H : BitVec 64 → Prop)
    (x : BitVec 64) : Prop :=
  C.pv tb x ∨ H x ∨ ∃ c, p = .claim c ∧ P.Xc c x

variable {V : DataMem} {Prog : Nat → BitVec 64 → MachineState → MachineState → DataMem → (BitVec 64 → Prop) → Prop → Prop}
  {Post : Nat → DataMem → Prop} {Lc Lw : G → Prop} {fl : Prop} {St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop}

variable (lib Call Spawn C P Prog) in
/-- **What `Atomic` asks of the instance's steps**, one step at a time, for a thread whose pointer is `tb`: at a phase
(never a claim's), a step that does not read in one piece reads only its private bytes (`reads`), a library call
writes only those (`wr`), and no step reads another thread's private byte or a claim's output, and it reads only
tracked bytes, its own, those a free worker may write, and the read-only ones (`others`); in claim `c` holding the
bytes `H`, not back in `drain`, the same with the claim's bytes, its output, its held bytes, and no other claim's
output (`creads`, `cwr`, `cothers`). -/
structure AtomFacts : Prop where
  reads : ∀ tb g s m q p, C.ph s = some p → ¬ OnePiece lib s m → Reads lib Call tb g s m q → C.pv tb q
  wr : ∀ tb g s m q p, C.ph s = some p → lib s.pc → Call.wr tb g (view s m) q → C.pv tb q
  others : ∀ tb g s m q p, C.ph s = some p → Reads lib Call tb g s m q →
    (∀ tb', tb' ≠ tb → ¬ C.pv tb' q) ∧ (∀ c, P.Cl c → ¬ P.wr c q) ∧
      (P.Trk q ∨ C.pv tb q ∨ C.own tb q ∨ C.ro q)
  creads : ∀ c tb k s m H fl g q, Prog c tb k s m H fl → C.ph s ≠ some .take → ¬ OnePiece lib s m →
    Reads lib Call tb g s m q → C.pv tb q ∨ H q ∨ P.Xc c q
  cwr : ∀ c tb k s m H fl g q, Prog c tb k s m H fl → C.ph s ≠ some .take → lib s.pc → Call.wr tb g (view s m) q →
    C.pv tb q ∨ H q ∨ P.wr c q
  cothers : ∀ c tb k s m H fl g q, Prog c tb k s m H fl → C.ph s ≠ some .take → Reads lib Call tb g s m q →
    (∀ tb', tb' ≠ tb → ¬ C.pv tb' q) ∧ (∀ c', P.Cl c' → P.wr c' q → c' = c) ∧
      (P.Trk q ∨ C.pv tb q ∨ C.own tb q ∨ H q ∨ C.ro q)

local notation "A" => arch lib Call Spawn
local notation "Iv" => Gen.Inv A x64Rd C P V Prog Post Call.own St
local notation "IW" => Gen.InvW A x64Rd C P V Prog Post

/-- **A move that is not thread `i`'s step keeps thread `i`'s pointer, its view of `Fr`, and a witness of the
invariant with its ghost phase and protocol state**, at a state of the invariant, thread 0 not stepping from
`out`. -/
theorem fr_move (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P Lc Lw)
    (hC : Gen.Claims A x64Rd C P V Prog Post Lc Call.own) (hHC : Gen.HeldCls A x64Rd C P Call.own)
    (hSt : Gen.Starts A x64Rd C P V Prog Post Call.own St Lc)
    {S S' : Sys MachineState DataMem Ent G} {Hb : Nat → BitVec 64 → Prop} {ls ms : Nat → MachineState}
    {ps : Nat → Gen.Ph} {jc : Nat → Nat} (hI : IW Hb fl Call.own St S ls ms ps jc) (hlc : Lc S.lib) {w i : Nat}
    (hi : i < P.T)
    (h : Flush A w S S' ∨ (Step A w S S' ∧ w ≠ i ∧ ∀ t, S.thr w = some t → C.ph t.st ≠ some .out)) :
    Gen.tbOf S' i = Gen.tbOf S i ∧
      Gen.Agree x64Rd (Fr C P (Gen.tbOf S i) (ps i) (Hb i)) (S'.view A i) (S.view A i) ∧
      ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → MachineState) (ps' : Nat → Gen.Ph) (jc' : Nat → Nat),
        IW Hb' fl' Call.own St S' ls' ms' ps' jc' ∧ ps' i = ps i ∧ ls' i = ls i ∧ Hb' i = Hb i := by
  obtain ⟨hthr, hbT, hph, hms, hbody, -, hpr, hh, -⟩ := id hI
  rcases h with hf | ⟨hs, hwi, hno⟩
  · obtain ⟨htb, hpv, hX, hH⟩ := Gen.flush_keep hL hok hC.sh hcls hC.word hbT hbody hpr hh hf hi
    refine ⟨htb, fun x hx ↦ ?_, Hb, fl, ls, ms, ps, jc, (Gen.inv_flush_w hL hC hok hcls hSt hI hlc hf).1, rfl, rfl,
      rfl⟩
    rcases hx with hx | hx | ⟨c, hp, hx⟩
    · exact hpv x hx
    · exact hH x hx
    · exact hX c hp x hx
  · obtain ⟨tw, htw⟩ := Gen.step_thr hs
    have hwT : w < P.T := (Gen.thr_ls hthr htw).1
    obtain ⟨htb, hpv, hX, hH⟩ :=
      Gen.step_keep hL hok hcls hC hHC hthr hph hms hbody hpr hh hlc hs hno hi (Ne.symm hwi)
        (fun hps t g l es ht hsd hmv hli ↦ hSt.mv _ _ _ _ _ _ _ _ w t g l es hI hlc hwT hps ht hs hsd hmv hli)
        (fun hps t ht ↦ hSt.sp _ _ _ _ _ _ _ w t hI hwT hps ht)
    obtain ⟨Hb', fl', ls', ms', ps', jc', hI', -, hk, -⟩ := Gen.inv_move_w hL hC hok hcls hHC hSt hI hlc (.inr ⟨hs, hno⟩)
    refine ⟨htb, fun x hx ↦ ?_, Hb', fl', ls', ms', ps', jc', hI', (hk i (Ne.symm hwi)).1, (hk i (Ne.symm hwi)).2.1,
      (hk i (Ne.symm hwi)).2.2⟩
    rcases hx with hx | hx | ⟨c, hp, hx⟩
    · exact hpv x hx
    · exact hH x hx
    · exact hX c hp x hx

/-- No step of thread `i` at the moment `m`: the move there is another thread's step, a flush, or none. -/
theorem move_not_i {r : Run A} {i m : Nat} (hn : ¬ (r.who m = i ∧ Step A i (r.s m) (r.s (m + 1)))) :
    Flush A (r.who m) (r.s m) (r.s (m + 1)) ∨ (Step A (r.who m) (r.s m) (r.s (m + 1)) ∧ r.who m ≠ i) ∨
      r.s (m + 1) = r.s m := by
  rcases r.next m with hs | hf | ⟨-, -, he⟩
  · exact .inr (.inl ⟨hs, fun h ↦ hn ⟨h, h ▸ hs⟩⟩)
  · exact .inl hf
  · exact .inr (.inr he)

/-- **The window's frame**: over moments at which thread `i` does not step, at states of the invariant whose
library's state is in `Lc`, thread 0 never stepping from `out`, from a witness at the window's start: a witness at
each moment with thread `i`'s ghost phase and protocol state, its pointer, and its view of `Fr` as they were. -/
theorem fr_window (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P Lc Lw)
    (hC : Gen.Claims A x64Rd C P V Prog Post Lc Call.own) (hHC : Gen.HeldCls A x64Rd C P Call.own)
    (hSt : Gen.Starts A x64Rd C P V Prog Post Call.own St Lc) {r : Run A}
    {i j : Nat} (hi : i < P.T) {Hb : Nat → BitVec 64 → Prop} {ls ms : Nat → MachineState} {ps : Nat → Gen.Ph}
    {jc : Nat → Nat} (hI : IW Hb fl Call.own St (r.s j) ls ms ps jc) :
    ∀ d, (∀ m, j ≤ m → m < j + d → ¬ (r.who m = i ∧ Step A i (r.s m) (r.s (m + 1)))) →
      (∀ m, j ≤ m → m < j + d → Lc (r.s m).lib) →
      (∀ m, j ≤ m → m < j + d → ∀ t, (r.s m).thr 0 = some t → C.ph t.st ≠ some .out) →
      ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → MachineState) (ps' : Nat → Gen.Ph) (jc' : Nat → Nat),
        IW Hb' fl' Call.own St (r.s (j + d)) ls' ms' ps' jc' ∧
        ps' i = ps i ∧ ls' i = ls i ∧ Hb' i = Hb i ∧ Gen.tbOf (r.s (j + d)) i = Gen.tbOf (r.s j) i ∧
        Gen.Agree x64Rd (Fr C P (Gen.tbOf (r.s j) i) (ps i) (Hb i)) ((r.s (j + d)).view A i) ((r.s j).view A i)
  | 0, _, _, _ => ⟨Hb, fl, ls, ms, ps, jc, hI, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
  | d + 1, hw, hlc, hno => by
    obtain ⟨Hb', fl', ls', ms', ps', jc', hI', hp, hl, hH, htb, hV⟩ := fr_window hL hok hcls hC hHC hSt hi hI d
      (fun m h1 h2 ↦ hw m h1 (by omega)) (fun m h1 h2 ↦ hlc m h1 (by omega)) (fun m h1 h2 ↦ hno m h1 (by omega))
    have hmv : r.s (j + d + 1) = r.s (j + d) ∨ Flush A (r.who (j + d)) (r.s (j + d)) (r.s (j + d + 1)) ∨
        (Step A (r.who (j + d)) (r.s (j + d)) (r.s (j + d + 1)) ∧ r.who (j + d) ≠ i ∧
          ∀ t, (r.s (j + d)).thr (r.who (j + d)) = some t → C.ph t.st ≠ some .out) := by
      rcases move_not_i (hw (j + d) (by omega) (by omega)) with hf | ⟨hs, hwi⟩ | he
      · exact .inr (.inl hf)
      · refine .inr (.inr ⟨hs, hwi, fun t ht ↦ ?_⟩)
        by_cases h0 : r.who (j + d) = 0
        · rw [h0] at ht; exact hno (j + d) (by omega) (by omega) t ht
        · exact Gen.inv_no_out hC hSt ⟨_, _, _, _, _, _, hI'⟩ h0 ht
      · exact .inl he
    rw [show j + (d + 1) = j + d + 1 by omega]
    rcases hmv with he | hm
    · rw [he]; exact ⟨Hb', fl', ls', ms', ps', jc', hI', hp, hl, hH, htb, hV⟩
    obtain ⟨htb', hV', Hb'', fl'', ls'', ms'', ps'', jc'', hI'', hp', hl', hH'⟩ :=
      fr_move hL hok hcls hC hHC hSt hI' (hlc (j + d) (by omega) (by omega)) hi hm
    rw [htb, hp, hH] at hV'
    exact ⟨Hb'', fl'', ls'', ms'', ps'', jc'', hI'', hp'.trans hp, hl'.trans hl, hH'.trans hH, htb'.trans htb,
      fun x hx ↦ (hV' x hx).trans (hV x hx)⟩

/-- **Thread `i` stands still over a window** in which it does not step: its state and pointer stay. -/
theorem st_window {r : Run A} {i j : Nat} {t0 : Thr MachineState} (h0 : (r.s j).thr i = some t0) :
    ∀ d, (∀ m, j ≤ m → m < j + d → ¬ (r.who m = i ∧ Step A i (r.s m) (r.s (m + 1)))) →
      ∃ t, (r.s (j + d)).thr i = some t ∧ t.st = t0.st ∧ t.tb = t0.tb
  | 0, _ => ⟨t0, h0, rfl, rfl⟩
  | d + 1, hw => by
    obtain ⟨t, ht, hs, hb⟩ := st_window h0 d fun m h1 h2 ↦ hw m h1 (by omega)
    rw [show j + (d + 1) = j + d + 1 by omega]
    rcases move_not_i (hw (j + d) (by omega) (by omega)) with hf | ⟨hst, hwi⟩ | he
    · exact ⟨t, by rw [(Gen.flush_shape hf).1]; exact ht, hs, hb⟩
    · obtain ⟨⟨t', ht', he, hb'⟩, -⟩ := Gen.step_other hst (Ne.symm hwi) ht
      exact ⟨t', ht', he.trans hs, hb'.trans hb⟩
    · rw [he]; exact ⟨t, ht, hs, hb⟩

/-- **A thread of the invariant steps at a phase or in its claim**: what it reads in several pieces is in `Fr` of
its pointer and ghost phase; a library call's writes are its private bytes or its claim's output. In its start, what
it reads is `hsR`'s (`WinInst.stReads`). -/
theorem fr_reads (hF : AtomFacts lib Call C P Prog) {S : Sys MachineState DataMem Ent G}
    {Hb : Nat → BitVec 64 → Prop} {ls ms : Nat → MachineState} {ps : Nat → Gen.Ph} {jc : Nat → Nat}
    (hI : IW Hb fl Call.own St S ls ms ps jc) {i : Nat} (hi : i < P.T) {t : Thr MachineState} (ht : S.thr i = some t)
    {g : G}
    (hsR : ps i = .start → ∀ q, Reads lib Call t.tb g t.st (S.view A i) q →
      (∀ tb', tb' ≠ t.tb → ¬ C.pv tb' q) ∧ (∀ c, P.Cl c → ¬ P.wr c q) ∧ ∀ k < P.T, k ≠ i → ¬ Hb k q) :
    (ps i ≠ .start → ¬ OnePiece lib t.st (S.view A i) → ∀ q, Reads lib Call t.tb g t.st (S.view A i) q →
        Fr C P t.tb (ps i) (Hb i) q) ∧
      (ps i ≠ .start → lib t.st.pc → ∀ q, Call.wr t.tb g (view t.st (S.view A i)) q →
        C.pv t.tb q ∨ Hb i q ∨ ∃ c, ps i = .claim c ∧ P.wr c q) ∧
      ∀ q, Reads lib Call t.tb g t.st (S.view A i) q →
        (∀ tb', tb' ≠ t.tb → ¬ C.pv tb' q) ∧ (∀ c, P.Cl c → P.wr c q → ps i = .claim c) ∧
        ∀ k < P.T, k ≠ i → ¬ Hb k q := by
  obtain ⟨hthr, -, hph, hms, hbody, -, -, hh, -⟩ := id hI
  -- a byte the thread may read is held by no other thread
  have hoth : ∀ q, (P.Trk q ∨ C.pv t.tb q ∨ C.own t.tb q ∨ Hb i q ∨ C.ro q) → ∀ k < P.T, k ≠ i → ¬ Hb k q :=
    fun q hq k hk hki hb ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hh.off k hk q hb
      rcases hq with h | h | h | h | h
      · exact h1 h
      · exact h2 _ h
      · exact h3 _ h
      · exact hh.apart i k hi hk (Ne.symm hki) q h hb
      · exact h4 h
  rcases Gen.thr_cases hthr hph hms hbody hi ht with ⟨c, hpc, -, hprog⟩ | hs | ⟨-, hp, -⟩
  rotate_left
  · refine ⟨fun h ↦ absurd hs h, fun h ↦ absurd hs h, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsR hs q hq
    exact ⟨h1, fun c hc hw ↦ absurd hw (h2 c hc), h3⟩
  rotate_right
  · by_cases htk : C.ph t.st = some .take
    · refine ⟨fun _ hone q hq ↦ .inl (hF.reads _ _ _ _ q _ htk hone hq),
        fun _ hl q hq ↦ .inl (hF.wr _ _ _ _ q _ htk hl hq), fun q hq ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hF.others _ _ _ _ q _ htk hq
      refine ⟨h1, fun c' hc' hw ↦ absurd hw (h2 c' hc'), hoth q ?_⟩
      rcases h3 with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
    · refine ⟨fun _ hone q hq ↦ ?_, fun _ hl q hq ↦ ?_, fun q hq ↦ ?_⟩
      · rcases hF.creads c _ _ _ _ _ _ _ q hprog htk hone hq with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨c, hpc, h⟩)
      · rcases hF.cwr c _ _ _ _ _ _ _ q hprog htk hl hq with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨c, hpc, h⟩)
      · obtain ⟨h1, h2, h3⟩ := hF.cothers c _ _ _ _ _ _ _ q hprog htk hq
        exact ⟨h1, fun c' hc' hw ↦ by rw [h2 c' hc' hw]; exact hpc, hoth q h3⟩
  · refine ⟨fun _ hone q hq ↦ .inl (hF.reads _ _ _ _ q _ hp hone hq),
      fun _ hl q hq ↦ .inl (hF.wr _ _ _ _ q _ hp hl hq), fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hF.others _ _ _ _ q _ hp hq
    refine ⟨h1, fun c' hc' hw ↦ absurd hw (h2 c' hc'), hoth q ?_⟩
    rcases h3 with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))

/-- **`Atomic`'s clause at each move up to thread 0's first arrival at `out`**: at states of the invariant whose
library's state is in `Lc`, for an instance with `AtomFacts`. -/
theorem atomicAt_upto (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P Lc Lw)
    (hC : Gen.Claims A x64Rd C P V Prog Post Lc Call.own) (hHC : Gen.HeldCls A x64Rd C P Call.own)
    (hSt : Gen.Starts A x64Rd C P V Prog Post Call.own St Lc)
    (hF : AtomFacts lib Call C P Prog) {r : Run A} {i k : Nat}
    (hiv : ∀ m ≤ k, Iv (r.s m) ∧ Lc (r.s m).lib)
    (hno : ∀ m ≤ k, ∀ t, (r.s m).thr 0 = some t → C.ph t.st ≠ some .out)
    (hstA : ∀ H, St i H (r.s k) → Pool.AtomicAt lib Call Spawn r i k)
    (hsR : ∀ (S : Sys MachineState DataMem Ent G) H w t g q, St w H S → S.thr w = some t →
      Reads lib Call t.tb g t.st (S.view A w) q →
      (∀ tb', tb' ≠ t.tb → ¬ C.pv tb' q) ∧ (∀ c, P.Cl c → ¬ P.wr c q) ∧ ∀ k < P.T, k ≠ w → ¬ H k q) :
    Pool.AtomicAt lib Call Spawn r i k := by
  intro t hwk hsk ht hone j hj hwin
  obtain ⟨Hb, fl, ls, ms, ps, jc, hIj⟩ := (hiv j hj).1
  obtain ⟨Hbk, flk, lsk, msk, psk, jck, hIk⟩ := (hiv k le_rfl).1
  have hi : i < P.T := (Gen.thr_ls hIk.1 ht).1
  -- the window's witnesses, thread `i`'s ghost phase kept
  have hch : ∀ m, j ≤ m → m ≤ k → ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → MachineState)
      (ps' : Nat → Gen.Ph) (jc' : Nat → Nat),
      IW Hb' fl' Call.own St (r.s m) ls' ms' ps' jc' ∧ ps' i = ps i ∧ Hb' i = Hb i ∧
      Gen.tbOf (r.s m) i = Gen.tbOf (r.s j) i ∧
      Gen.Agree x64Rd (Fr C P (Gen.tbOf (r.s j) i) (ps i) (Hb i)) ((r.s m).view A i) ((r.s j).view A i) := by
    intro m h1 h2
    obtain ⟨hb, f, a, b, c, d, hw, hp, -, hH, htb, hV⟩ := fr_window hL hok hcls hC hHC hSt hi hIj (m - j)
      (fun m' h1' h2' ↦ hwin m' h1' (by omega)) (fun m' h1' h2' ↦ (hiv m' (by omega)).2)
      (fun m' h1' h2' ↦ hno m' (by omega))
    rw [show j + (m - j) = m by omega] at hw htb hV
    exact ⟨hb, f, a, b, c, d, hw, hp, hH, htb, hV⟩
  -- thread `i` at each moment of the window: the same state
  obtain ⟨t0, h0⟩ := Gen.thr_some (s := ms i) (by rw [hIj.1 i]; simp [hi])
  have hsame : ∀ m, j ≤ m → m ≤ k → ∃ tm, (r.s m).thr i = some tm ∧ tm.st = t.st ∧ tm.tb = t.tb := by
    intro m h1 h2
    obtain ⟨tm, htm, hs, hb⟩ := st_window h0 (m - j) fun m' h1' h2' ↦ hwin m' h1' (by omega)
    obtain ⟨tk, htk, hs', hb'⟩ := st_window h0 (k - j) fun m' h1' h2' ↦ hwin m' h1' (by omega)
    rw [show j + (k - j) = k by omega, ht] at htk
    cases htk
    rw [show j + (m - j) = m by omega] at htm
    exact ⟨tm, htm, hs.trans hs'.symm, hb.trans hb'.symm⟩
  obtain ⟨HbK, flK, lsK, msK, psK, jcK, hIK, hpK, hHK, htbK, hVK⟩ := hch k hj le_rfl
  -- a worker in its start: the start's own atomicity (`hstA`)
  by_cases hps : ps i = .start
  · exact hstA _ (hIK.2.2.2.2.2.2.2.2 i hi (hpK.trans hps)).1 t hwk hsk ht hone j hj hwin
  have hpsK : psK i ≠ .start := fun h ↦ hps (hpK.symm.trans h)
  have htbt : Gen.tbOf (r.s k) i = t.tb := Gen.tbOf_some ht
  obtain ⟨hrd, hwr, -⟩ := fr_reads hF hIK hi ht (g := (r.s k).lib)
    (fun h ↦ absurd h hpsK)
  refine ⟨fun q hq ↦ ?_, fun hlib q hwq j' h1 h2 t' ht' hst hrd' ↦ ?_⟩
  · have hfq := hrd hpsK hone q hq
    rw [hpK, hHK, ← htbt, htbK] at hfq
    exact (hVK q hfq).symm
  · -- another thread steps at `j'`, reading a byte the call writes
    have hw' : r.who j' ≠ i := fun h ↦ hwin j' h1 h2 ⟨h, h ▸ hst⟩
    obtain ⟨Hb', fl', ls', ms', ps', jc', hI', hp', hH', -, -⟩ := hch j' h1 (by omega)
    have hwT : r.who j' < P.T := (Gen.thr_ls hI'.1 ht').1
    obtain ⟨-, -, hno'⟩ := fr_reads hF hI' hwT ht' (g := (r.s j').lib)
      fun hs' q hq ↦ hsR _ _ _ _ _ q (hI'.2.2.2.2.2.2.2.2 _ hwT hs').1 ht' hq
    obtain ⟨hno1, hno2, hno3⟩ := hno' q hrd'
    obtain ⟨tm, htm, -, hbm⟩ := hsame j' h1 (by omega)
    rcases hwr hpsK hlib q hwq with h | h | ⟨c, hpc, h⟩
    · exact hno1 t.tb (fun he ↦ hI'.2.2.2.2.2.2.1.dtb i (r.who j') hi hwT (Ne.symm hw')
        (by rw [Gen.tbOf_some htm, Gen.tbOf_some ht', hbm, he])) h
    · exact hno3 i hi (Ne.symm hw') (by rw [hH', ← hHK]; exact h)
    · rw [hpK] at hpc
      have hpi : ps' i = .claim c := hp'.trans hpc
      obtain ⟨hP, hc⟩ := Gen.inv_claim hI'.2.2.2.2.1 hi hpi
      have hpw := hno2 c hc h
      exact hw' (hP.uniq _ _ c hwT hi (by rw [hpw]; rfl) (by rw [hpi]; rfl))

omit [Host] in
/-- **A step's effect on the library's state**: none, or a move's from the state the thread stood at, or a spawn. -/
theorem step_lib {L M B G' : Type} {A' : Arch L M B G'} {S S' : Sys L M B G'} {i : Nat} {t : Thr L}
    (h : Step A' i S S') (ht : S.thr i = some t) :
    S'.lib = S.lib ∨ (∃ m g l es, Moves A' t.tb S.lib (t.st, m) g (l, es) ∧ S'.lib = g) ∨
      ∃ g l m o, A'.spawn t.tb S.lib (t.st, S.mem) g (l, m) o := by
  cases h with
  | exec ht' _ _ _ _ _ hmv _ => rw [ht] at ht'; cases ht'; exact .inr (.inl ⟨_, _, _, _, hmv, rfl⟩)
  | execD ht' _ _ _ _ _ hmv _ => rw [ht] at ht'; cases ht'; exact .inr (.inl ⟨_, _, _, _, hmv, rfl⟩)
  | sleep => exact .inl rfl
  | wake W R ht' _ _ _ hmv _ _ _ _ => rw [ht] at ht'; cases ht'; exact .inr (.inl ⟨_, _, _, _, hmv, rfl⟩)
  | spurious => exact .inl rfl
  | resume ht' _ _ hmv _ => rw [ht] at ht'; cases ht'; exact .inr (.inl ⟨_, _, _, _, hmv, rfl⟩)
  | spawn j ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact .inr (.inr ⟨_, _, _, _, hs⟩)

variable (lib Call Spawn C Prog) in
/-- **What `LibOff` asks of the instance**: at a library's state of `Lg` (the claims' set, `Gen.Claims.keep` keeps
it along the invariant's states), a step off the library of a thread at a phase (`off`) or in its claim, not back in
`drain` (`coff`), touches no byte the library owns. -/
structure LibFacts (Lg : G → Prop) : Prop where
  off : ∀ (g : G) (s : MachineState) (m : DataMem) (p : Gen.Ph), Lg g → C.ph s = some p → ¬ lib s.pc →
    stepS Host.exe (view s m) fun _ rs ws ↦ ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own g a
  coff : ∀ (g : G) c tb k (s : MachineState) (m : DataMem) H fl, Lg g → Prog c tb k s m H fl →
    C.ph s ≠ some .take →
    ¬ lib s.pc → stepS Host.exe (view s m) fun _ rs ws ↦ ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own g a

/-- **`LibOff`'s clause at a move from a state of the invariant** whose library's state is in `Lg`. -/
theorem libOffAt_of {Lg : G → Prop} (hLF : LibFacts lib Call C Prog Lg) {r : Run A} {i k : Nat} (hI : Iv (r.s k))
    (hlg : Lg (r.s k).lib) (hsO : ∀ H, St i H (r.s k) → Pool.LibOffAt lib Call Spawn r i k) :
    Pool.LibOffAt lib Call Spawn r i k := by
  intro t hw hs' ht hnl
  obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hbody, -, -, -, hsts⟩ := hI
  have hi : i < P.T := (Gen.thr_ls hthr ht).1
  rcases Gen.thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hp, -⟩
  rotate_left
  · exact hsO _ (hsts i hi hs).1 t hw hs' ht hnl
  rotate_right
  · by_cases htk : C.ph t.st = some .take
    · exact hLF.off _ _ _ _ hlg htk hnl
    · exact hLF.coff _ _ _ _ _ _ _ _ hlg hprog htk hnl
  · exact hLF.off _ _ _ _ hlg hp hnl

end

end ProverAsm.Threads.Inv
