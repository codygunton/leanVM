import ProverX64V3Clmul.Runtime.Threads.Inv.Shape

/-!
# WINDOW's `upto`, `Atomic`'s half: from the invariant's frame and the steps' reads

Up to thread 0's first arrival at `out`, every state of the run is one of the invariant's (`Gen.inv_upto`). There a
move that is not thread `i`'s leaves thread `i`'s view of the bytes `Fr` (its private bytes, and its claim's when it
runs one: `Gen.step_keep`, `Gen.flush_keep`), and `Fr` itself. So, for an instance whose steps that read in several
pieces read only `Fr`'s bytes, whose library calls write only them, and whose steps read no other thread's private
byte and no output of a claim they do not run (`AtomFacts`), each step before `out` meets `Atomic`'s clause
(`atomicAt_upto`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {C : Gen.Cls MachineState} {P : Gen.Site}

/-- **The bytes thread `i` may read in several pieces at `S`**: its private bytes, and its claim's when it runs
one. -/
def Fr (C : Gen.Cls MachineState) (P : Gen.Site) (S : Sys MachineState DataMem Ent G) (i : Nat)
    (x : BitVec 64) : Prop :=
  C.pv (Gen.tbOf S i) x ∨ ∃ c t, S.thr i = some t ∧ C.ph t.st = some (.claim c) ∧ P.Xc c x

variable (lib Call Spawn C P) in
/-- **What `Atomic` asks of the instance's steps**, one step at a time, for a thread at a phase whose pointer is
`tb`: a step that does not read in one piece reads only its private bytes and its claim's (`reads`); a library
call writes only those and its claim's output (`wr`); and no step reads another thread's private byte, or the
output of a claim it does not run (`others`). -/
structure AtomFacts : Prop where
  reads : ∀ tb g s m q p, C.ph s = some p → ¬ OnePiece lib s m → Reads lib Call tb g s m q →
    C.pv tb q ∨ ∃ c, p = .claim c ∧ P.Xc c q
  wr : ∀ tb g s m q p, C.ph s = some p → lib s.pc → Call.wr tb g (view s m) q →
    C.pv tb q ∨ ∃ c, p = .claim c ∧ P.wr c q
  others : ∀ tb g s m q p, C.ph s = some p → Reads lib Call tb g s m q →
    (∀ tb', tb' ≠ tb → ¬ C.pv tb' q) ∧ ∀ c, P.Cl c → P.wr c q → p = .claim c

variable {V : DataMem} {Prog : Nat → BitVec 64 → MachineState → DataMem → Prop} {Post : Nat → DataMem → Prop}

local notation "A" => arch lib Call Spawn
local notation "Iv" => Gen.Inv A x64Rd C P V Prog Post

/-- At a state of the invariant, thread `i`'s pointer and phase. -/
theorem inv_thr {S : Sys MachineState DataMem Ent G} (hI : Iv S) {i : Nat} {t : Thr MachineState}
    (ht : S.thr i = some t) : i < P.T ∧ Gen.tbOf S i = t.tb ∧ ∃ p, C.ph t.st = some p := by
  obtain ⟨ls, ps, jc, hthr, -, hph, -⟩ := hI
  obtain ⟨hi, hst⟩ := Gen.thr_ls hthr ht
  exact ⟨hi, Gen.tbOf_some ht, ps i, by rw [hst]; exact (hph i hi).1⟩

/-- **A move that is not thread `i`'s step keeps `Fr` and thread `i`'s view of it**, at a state of the invariant,
thread 0 not stepping from `out`. -/
theorem fr_move (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P)
    {S S' : Sys MachineState DataMem Ent G} (hI : Iv S) {w i : Nat} (hi : i < P.T)
    (h : Flush A w S S' ∨ (Step A w S S' ∧ w ≠ i ∧ ∀ t, S.thr w = some t → C.ph t.st ≠ some .out)) :
    (∀ x, Fr C P S' i x ↔ Fr C P S i x) ∧ Gen.Agree x64Rd (Fr C P S i) (S'.view A i) (S.view A i) := by
  have hk : Gen.tbOf S' i = Gen.tbOf S i ∧ Gen.Agree x64Rd (C.pv (Gen.tbOf S i)) (S'.view A i) (S.view A i) ∧
      ∀ c t, S.thr i = some t → C.ph t.st = some (.claim c) →
        Gen.Agree x64Rd (P.Xc c) (S'.view A i) (S.view A i) := by
    rcases h with hf | ⟨hs, hwi, hno⟩
    · exact Gen.flush_keep hL hok hI hf hi
    · exact Gen.step_keep hL hok hcls hI hs hno hi (Ne.symm hwi)
  have hst : ∀ t, S.thr i = some t → ∃ t', S'.thr i = some t' ∧ t'.st = t.st := fun t ht ↦ by
    rcases h with hf | ⟨hs, hwi, -⟩
    · exact ⟨t, by rw [(Gen.flush_shape hf).1]; exact ht, rfl⟩
    · obtain ⟨⟨t', ht', he, -⟩, -⟩ := Gen.step_other hs (Ne.symm hwi) ht
      exact ⟨t', ht', he⟩
  have hst' : ∀ t', S'.thr i = some t' → ∃ t, S.thr i = some t ∧ t'.st = t.st := fun t' ht' ↦ by
    obtain ⟨ls, ps, jc, hthr, -⟩ := hI
    obtain ⟨t, ht⟩ := Gen.thr_some (s := ls i) (by rw [hthr i]; simp [hi])
    obtain ⟨t'', h1, h2⟩ := hst t ht
    rw [ht'] at h1; cases h1
    exact ⟨t, ht, h2⟩
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rcases hx with hx | ⟨c, t', ht', hc, hx⟩
    · exact .inl (hk.1 ▸ hx)
    · obtain ⟨t, ht, he⟩ := hst' t' ht'
      exact .inr ⟨c, t, ht, he ▸ hc, hx⟩
  · rcases hx with hx | ⟨c, t, ht, hc, hx⟩
    · exact .inl (hk.1.symm ▸ hx)
    · obtain ⟨t', ht', he⟩ := hst t ht
      exact .inr ⟨c, t', ht', he ▸ hc, hx⟩
  · rcases hx with hx | ⟨c, t, ht, hc, hx⟩
    · exact hk.2.1 x hx
    · exact hk.2.2 c t ht hc x hx

/-- No step of thread `i` at the moment `m`: the move there is another thread's step, a flush, or none. -/
theorem move_not_i {r : Run A} {i m : Nat} (hn : ¬ (r.who m = i ∧ Step A i (r.s m) (r.s (m + 1)))) :
    Flush A (r.who m) (r.s m) (r.s (m + 1)) ∨ (Step A (r.who m) (r.s m) (r.s (m + 1)) ∧ r.who m ≠ i) ∨
      r.s (m + 1) = r.s m := by
  rcases r.next m with hs | hf | ⟨-, -, he⟩
  · exact .inr (.inl ⟨hs, fun h ↦ hn ⟨h, h ▸ hs⟩⟩)
  · exact .inl hf
  · exact .inr (.inr he)

/-- **The window's frame**: over moments at which thread `i` does not step, at states of the invariant, thread 0
never stepping from `out`, `Fr` and thread `i`'s view of it stay. -/
theorem fr_window (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P) {r : Run A} {i j : Nat}
    (hi : i < P.T) :
    ∀ d, (∀ m, j ≤ m → m < j + d → ¬ (r.who m = i ∧ Step A i (r.s m) (r.s (m + 1)))) →
      (∀ m, j ≤ m → m < j + d → Iv (r.s m)) →
      (∀ m, j ≤ m → m < j + d → ∀ t, (r.s m).thr 0 = some t → C.ph t.st ≠ some .out) →
      (∀ x, Fr C P (r.s (j + d)) i x ↔ Fr C P (r.s j) i x) ∧
        Gen.Agree x64Rd (Fr C P (r.s j) i) ((r.s (j + d)).view A i) ((r.s j).view A i)
  | 0, _, _, _ => ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  | d + 1, hw, hiv, hno => by
    obtain ⟨hF, hV⟩ := fr_window hL hok hcls hi d (fun m h1 h2 ↦ hw m h1 (by omega))
      (fun m h1 h2 ↦ hiv m h1 (by omega)) (fun m h1 h2 ↦ hno m h1 (by omega))
    have hI := hiv (j + d) (by omega) (by omega)
    have hstep : (∀ x, Fr C P (r.s (j + d + 1)) i x ↔ Fr C P (r.s (j + d)) i x) ∧
        Gen.Agree x64Rd (Fr C P (r.s (j + d)) i) ((r.s (j + d + 1)).view A i) ((r.s (j + d)).view A i) := by
      rcases move_not_i (hw (j + d) (by omega) (by omega)) with hf | ⟨hs, hwi⟩ | he
      · exact fr_move hL hok hcls hI hi (.inl hf)
      · refine fr_move hL hok hcls hI hi (.inr ⟨hs, hwi, fun t ht ↦ ?_⟩)
        by_cases h0 : r.who (j + d) = 0
        · rw [h0] at ht; exact hno (j + d) (by omega) (by omega) t ht
        · exact Gen.inv_no_out hI h0 ht
      · rw [he]; exact ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
    rw [show j + (d + 1) = j + d + 1 by omega]
    exact ⟨fun x ↦ (hstep.1 x).trans (hF x), fun x hx ↦
      (hstep.2 x ((hF x).2 hx)).trans (hV x hx)⟩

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

/-- **`Atomic`'s clause at each move up to thread 0's first arrival at `out`**: at states of the invariant, for an
instance with `AtomFacts`. -/
theorem atomicAt_upto (hL : Gen.Laws A x64Rd) (hok : P.Ok) (hcls : Gen.Classified A x64Rd C P)
    (hF : AtomFacts lib Call C P) {r : Run A} {i k : Nat} (hiv : ∀ m ≤ k, Iv (r.s m))
    (hno : ∀ m ≤ k, ∀ t, (r.s m).thr 0 = some t → C.ph t.st ≠ some .out) : Pool.AtomicAt lib Call Spawn r i k := by
  intro t _ _ ht hone j hj hwin
  obtain ⟨hi, htb, p, hp⟩ := inv_thr (hiv k le_rfl) ht
  -- thread `i` at the window's start, the same state
  obtain ⟨ls, ps, jc, hthr, -⟩ := hiv j hj
  obtain ⟨t0, h0⟩ := Gen.thr_some (s := ls i) (by rw [hthr i]; simp [hi])
  have hsame : ∀ m, j ≤ m → m ≤ k → ∃ tm, (r.s m).thr i = some tm ∧ tm.st = t.st ∧ tm.tb = t.tb := by
    intro m h1 h2
    obtain ⟨tm, htm, hs, hb⟩ := st_window h0 (m - j) fun m' h1' h2' ↦ hwin m' h1' (by omega)
    obtain ⟨tk, htk, hs', hb'⟩ := st_window h0 (k - j) fun m' h1' h2' ↦ hwin m' h1' (by omega)
    rw [show j + (k - j) = k by omega, ht] at htk
    cases htk
    rw [show j + (m - j) = m by omega] at htm
    exact ⟨tm, htm, hs.trans hs'.symm, hb.trans hb'.symm⟩
  obtain ⟨hFr, hV⟩ := fr_window hL hok hcls hi (k - j)
    (fun m h1 h2 ↦ hwin m h1 (by omega)) (fun m h1 h2 ↦ hiv m (by omega)) (fun m h1 h2 ↦ hno m (by omega))
  rw [show j + (k - j) = k by omega] at hFr hV
  refine ⟨fun q hq ↦ ?_, fun hlib q hwq j' h1 h2 t' ht' hst hrd ↦ ?_⟩
  · have hfq : Fr C P (r.s k) i q := by
      rcases hF.reads _ _ _ _ q p hp hone hq with h | ⟨c, rfl, h⟩
      · exact .inl (htb ▸ h)
      · exact .inr ⟨c, t, ht, hp, h⟩
    exact (hV q ((hFr q).1 hfq)).symm
  · -- another thread steps at `j'`, reading a byte the call writes
    have hw' : r.who j' ≠ i := fun h ↦ hwin j' h1 h2 ⟨h, h ▸ hst⟩
    have hIj := hiv j' (by omega)
    obtain ⟨hwT, htb', p', hp'⟩ := inv_thr hIj ht'
    obtain ⟨hno1, hno2⟩ := hF.others _ _ _ _ q p' hp' hrd
    obtain ⟨tm, htm, hsm, hbm⟩ := hsame j' h1 (by omega)
    rcases hF.wr _ _ _ _ q p hp hlib hwq with h | ⟨c, rfl, h⟩
    · obtain ⟨-, -, -, -, -, -, -, -, hpr⟩ := hIj
      exact hno1 t.tb (fun he ↦ hpr.dtb i (r.who j') hi hwT (Ne.symm hw')
        (by rw [Gen.tbOf_some htm, htb', hbm, he])) h
    · obtain ⟨ls', ps', jc', hthr', -, hph', hbody', -⟩ := hIj
      have hcm : C.ph tm.st = some (.claim c) := by rw [hsm]; exact hp
      obtain ⟨-, hpi, hP, hc⟩ := Gen.inv_claim hthr' hph' hbody' htm hcm
      have hpw := hno2 c hc h
      obtain ⟨-, hpw', -⟩ := Gen.inv_claim hthr' hph' hbody' ht' (hpw ▸ hp')
      exact hw' (hP.uniq _ _ c hwT hi (by rw [hpw']; rfl) (by rw [hpi]; rfl))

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

variable (lib Call Spawn C) in
/-- **What `LibOff` asks of the instance**: a set `Lg` of the library's states, kept by every move of a thread at a
phase, at which a step of a thread at a phase off the library touches no byte the library owns. -/
structure LibFacts (Lg : G → Prop) : Prop where
  move : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (g' : G) (l : MachineState) (es : List Ent)
    (p : Gen.Ph), C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lg g → Lg g'
  off : ∀ (g : G) (s : MachineState) (m : DataMem) (p : Gen.Ph), Lg g → C.ph s = some p → ¬ lib s.pc →
    stepS Host.exe (view s m) fun _ rs ws ↦ ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own g a

/-- **The library's state stays in `Lg`** along the run while its states are the invariant's. -/
theorem lg_run (hcls : Gen.Classified A x64Rd C P) {Lg : G → Prop} (hLF : LibFacts lib Call Spawn C Lg)
    {r : Run A} {k : Nat} (hiv : ∀ m ≤ k, Iv (r.s m)) (h0 : Lg (r.s 0).lib) : ∀ m ≤ k, Lg (r.s m).lib
  | 0, _ => h0
  | m + 1, hm => by
    have ih := lg_run hcls hLF hiv h0 m (by omega)
    rcases r.next m with hs | hf | ⟨-, -, he⟩
    · obtain ⟨t, ht⟩ := Gen.step_thr hs
      obtain ⟨-, -, p, hp⟩ := inv_thr (hiv m (by omega)) ht
      rcases step_lib hs ht with he | ⟨m', g, l, es, hmv, he⟩ | ⟨g, l, m', o, hsp⟩
      · rw [he]; exact ih
      · rw [he]; exact hLF.move _ _ _ _ _ _ _ p hp hmv ih
      · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)
    · rw [(Gen.flush_shape hf).2.1]; exact ih
    · rw [he]; exact ih

/-- **`LibOff`'s clause at each move while the states are the invariant's.** -/
theorem libOffAt_upto (hcls : Gen.Classified A x64Rd C P) {Lg : G → Prop} (hLF : LibFacts lib Call Spawn C Lg)
    {r : Run A} {i k : Nat} (hiv : ∀ m ≤ k, Iv (r.s m)) (h0 : Lg (r.s 0).lib) : Pool.LibOffAt lib Call Spawn r i k := by
  intro t _ _ ht hnl
  obtain ⟨-, -, p, hp⟩ := inv_thr (hiv k le_rfl) ht
  exact hLF.off _ _ _ p (lg_run hcls hLF hiv h0 k le_rfl) hp hnl

end

end ProverAsm.Threads.Inv
