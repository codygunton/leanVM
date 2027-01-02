module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitEnd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitEnd
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public meta import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy

/-!
# A full leaf's split: the walks, for every key's index

The split's steps (`sa_step`, `step_sb`, ...) take a walk (`run … = some leaves`) and its checks.
Here each cut's walks for the twelve key's indices `i < 12` are one check (`saChk i`, `sbChk i`, …),
generic in `i`: the walk's leaves (`walkOk`: their conditions and stops, then the checks on each
state), the ranges a state writes taken as `wLim`. One `decide +kernel` per cut runs the walks and
the checks for every `i` in this module, and `sa_reach`, `sb_reach`, … give each step from its
check.

`split_leaf`: `SA i` to the climb, a new root, or `.LBB188_329` (`malloc` failed). The walk from
`SA' i` decides `.LBB188_342` (`slice_index_fail`) dead; `step_e`, `.LBB188_216`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## A walk's leaves, checked -/

/-- A leaf's shape and checks: its conditions, its stop, the checks on its state. -/
abbrev LeafSpec := List (SBool × Bool) × Stop × (SState → Bool)

/-- The leaves, one for each spec, in order: its conditions and stop, its state's checks. -/
def leavesOk : List Leaf → List LeafSpec → Bool
  | [], [] => true
  | lf :: lv, (c, s, q) :: sp =>
    decide (lf.conds = c) && decide (lf.stop = s) && q lf.S && leavesOk lv sp
  | _, _ => false

/-- The walk `t` ends with leaves as `sp`. -/
def walkOk (t : Option (List Leaf)) (sp : List LeafSpec) : Bool :=
  match t with
  | some lv => leavesOk lv sp
  | none => false

theorem leavesOk_cons {lv : List Leaf} {c : List (SBool × Bool)} {s : Stop} {q : SState → Bool}
    {sp : List LeafSpec} (h : leavesOk lv ((c, s, q) :: sp) = true) :
    ∃ S0 lv', lv = ⟨c, S0, s⟩ :: lv' ∧ q S0 = true ∧ leavesOk lv' sp = true := by
  match lv, h with
  | ⟨c', S0, s'⟩ :: lv', h =>
    simp only [leavesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hq⟩, hl⟩ := h
    exact ⟨S0, lv', rfl, hq, hl⟩

theorem walkOk_some {t : Option (List Leaf)} {sp : List LeafSpec} (h : walkOk t sp = true) :
    ∃ lv, t = some lv ∧ leavesOk lv sp = true := by
  match t, h with
  | some lv, h => exact ⟨lv, rfl, h⟩

/-- **A one-leaf walk** from its check. -/
theorem walkOk1 {t : Option (List Leaf)} {c : List (SBool × Bool)} {s : Stop} {q : SState → Bool}
    (h : walkOk t [(c, s, q)] = true) : ∃ S0, t = some [⟨c, S0, s⟩] ∧ q S0 = true := by
  obtain ⟨lv, rfl, h⟩ := walkOk_some h
  obtain ⟨S0, lv, rfl, hq, h⟩ := leavesOk_cons h
  match lv, h with
  | [], _ => exact ⟨S0, rfl, hq⟩

/-- **A two-leaf walk** from its check. -/
theorem walkOk2 {t : Option (List Leaf)} {c c' : List (SBool × Bool)} {s s' : Stop}
    {q q' : SState → Bool} (h : walkOk t [(c, s, q), (c', s', q')] = true) :
    ∃ S0 S1, t = some [⟨c, S0, s⟩, ⟨c', S1, s'⟩] ∧ q S0 = true ∧ q' S1 = true := by
  obtain ⟨lv, rfl, h⟩ := walkOk_some h
  obtain ⟨S0, lv, rfl, hq, h⟩ := leavesOk_cons h
  obtain ⟨S1, lv, rfl, hq', h⟩ := leavesOk_cons h
  match lv, h with
  | [], _ => exact ⟨S0, S1, rfl, hq, hq'⟩

/-- **A three-leaf walk** from its check. -/
theorem walkOk3 {t : Option (List Leaf)} {c c' c'' : List (SBool × Bool)} {s s' s'' : Stop}
    {q q' q'' : SState → Bool} (h : walkOk t [(c, s, q), (c', s', q'), (c'', s'', q'')] = true) :
    ∃ S0 S1 S2, t = some [⟨c, S0, s⟩, ⟨c', S1, s'⟩, ⟨c'', S2, s''⟩] ∧ q S0 = true ∧
      q' S1 = true ∧ q'' S2 = true := by
  obtain ⟨lv, rfl, h⟩ := walkOk_some h
  obtain ⟨S0, lv, rfl, hq, h⟩ := leavesOk_cons h
  obtain ⟨S1, lv, rfl, hq', h⟩ := leavesOk_cons h
  obtain ⟨S2, lv, rfl, hq'', h⟩ := leavesOk_cons h
  match lv, h with
  | [], _ => exact ⟨S0, S1, S2, rfl, hq, hq', hq''⟩

/-- The ranges a walk's state writes. -/
def wLim (S : SState) : List (Nat × Nat × Nat) := S.mem.map fun w => (w.r, w.off, w.off + w.n)

/-- A range of a split walk's writes is `B`'s frame or within a node (`copy_step`'s `cov`). -/
def covS (σ : List (Nat × Sym)) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  covered σ [] A B q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))

/-! ## The checks, for every key's index -/

/-- `SA' i`: the null test. -/
def saChk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (SA' i).i (SA' i).S)
    [([(c81, true)], .at stopAt, fun S0 => decide (S0.reg .rsp = some (.ptr 0 8))),
     ([(c81, false)], .at (SB i).i, fun S1 =>
       edgeOkF 18 [] (SA' i) (SB i) 12 S1 [] && writesWithin S1 [])] &&
  (SA' i).dirty.all (covered [] [] (SA' i) (SB i))

/-- `SB i`: the new node's `parent` and length, the keys' `memcpy`. -/
def sbChk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (SB i).i (SB i).S) [([], .call "memcpy" (C1 i).i, fun S0 =>
    let dst := [(12, 8, 8 + 8 * (10 - smid i))]
    callOk2 (σMid i) [] [] (SB i) (C1 i) 13 S0 (wLim S0) dst [] && writesWithin S0 (wLim S0) &&
    LimOk (wLim S0) && ((SB i).dirty ++ wLim S0 ++ dst).all (covS (σMid i) (SB i) (C1 i)) &&
    decide (S0.reg .rsp = some (.ptr 0 0)) && decide (S0.reg .rdi = some (.ptr 12 ((8 : Nat) : Int))) &&
    decide (S0.reg .rsi = some (.ptr 11 ((8 + 8 * (smid i + 1) : Nat) : Int))) &&
    decide (S0.reg .rdx = some (.lit (8 * (10 - smid i)))) && limIn (wLim S0) 11 [] &&
    decide (∀ t : Nat, t < 8 → findWrite 12 (0 + t) S0.mem = some (.lit 0, t)) &&
    decide (∀ t : Nat, t < 2 → findWrite 12 (362 + t) S0.mem = some (.lit (10 - smid i), t)))]

/-- `C1 i`: the values' `memcpy`. -/
def c1Chk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (C1 i).i (C1 i).S) [([], .call "memcpy" (C2 i).i, fun S0 =>
    let dst := [(12, 96, 96 + 24 * (10 - smid i))]
    callOk2 [] [] [] (C1 i) (C2 i) 13 S0 (wLim S0) dst [] && writesWithin S0 (wLim S0) &&
    LimOk (wLim S0) && ((C1 i).dirty ++ wLim S0 ++ dst).all (covS [] (C1 i) (C2 i)) &&
    decide (S0.reg .rsp = some (.ptr 0 0)) &&
    decide (S0.reg .rdi = some (.ptr 12 ((96 : Nat) : Int))) &&
    decide (S0.reg .rsi = some (.ptr 11 ((96 + 24 * (smid i + 1) : Nat) : Int))) &&
    decide (S0.reg .rdx = some (.lit (24 * (10 - smid i)))) && limIn (wLim S0) 11 [] &&
    limIn (wLim S0) 12 [])]

/-- The leaf's length written at `C2 i`'s walk. -/
def lenW (i : Nat) (S0 : SState) : Bool :=
  limIn (wLim S0) 11 [(362, 364)] && limIn (wLim S0) 12 [] &&
    decide (∀ t : Nat, t < 2 → findWrite 11 (362 + t) S0.mem = some (.lit (smid i), t))

/-- `C2 i`: the leaf's length, then the keys' `memmove` from the key on, or `E i` when the key goes
last. -/
def c2Chk (i : Nat) : Bool :=
  if sidx i < sxlen i then
    walkOk (run code jt ecuts (C2 i).i (C2 i).S) [([], .call "memmove" (M1 i).i, fun S0 =>
      let dst := [(sxr i, 8 + 8 * (sidx i + 1), 8 + 8 * (sidx i + 1) + 8 * (sxlen i - sidx i))]
      callOk2 [] [] [] (C2 i) (M1 i) 13 S0 (wLim S0) dst [] && writesWithin S0 (wLim S0) &&
      LimOk (wLim S0) && ((C2 i).dirty ++ wLim S0 ++ dst).all (covS [] (C2 i) (M1 i)) &&
      decide (S0.reg .rsp = some (.ptr 0 0)) &&
      decide (S0.reg .rdi = some (.ptr (sxr i) ((8 + 8 * (sidx i + 1) : Nat) : Int))) &&
      decide (S0.reg .rsi = some (.ptr (sxr i) ((8 + 8 * sidx i : Nat) : Int))) &&
      decide (S0.reg .rdx = some (.lit (8 * (sxlen i - sidx i)))) && lenW i S0)]
  else
    walkOk (run code jt ecuts (C2 i).i (C2 i).S) [([], .at (E i).i, fun S0 =>
      edgeOkF 18 [] (C2 i) (E i) 13 S0 (wLim S0) && writesWithin S0 (wLim S0) &&
      LimOk (wLim S0) && ((C2 i).dirty ++ wLim S0).all (covS [] (C2 i) (E i)) && lenW i S0)]

/-- `M1 i`: the values' `memmove` from the key on. -/
def m1Chk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (M1 i).i (M1 i).S) [([], .call "memmove" (M2 i).i, fun S0 =>
    let dst := [(sxr i, 96 + 24 * (sidx i + 1), 96 + 24 * (sidx i + 1) + 24 * (sxlen i - sidx i))]
    callOk2 [] [] [] (M1 i) (M2 i) 13 S0 (wLim S0) dst [] && writesWithin S0 (wLim S0) &&
    LimOk (wLim S0) && ((M1 i).dirty ++ wLim S0 ++ dst).all (covS [] (M1 i) (M2 i)) &&
    decide (S0.reg .rsp = some (.ptr 0 0)) &&
    decide (S0.reg .rdi = some (.ptr (sxr i) ((96 + 24 * (sidx i + 1) : Nat) : Int))) &&
    decide (S0.reg .rsi = some (.ptr (sxr i) ((96 + 24 * sidx i : Nat) : Int))) &&
    decide (S0.reg .rdx = some (.lit (24 * (sxlen i - sidx i)))) && limIn (wLim S0) 11 [] &&
    limIn (wLim S0) 12 [])]

/-- `M2 i`: to `E i`, nothing written. -/
def m2Chk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (M2 i).i (M2 i).S) [([], .at (E i).i, fun S0 =>
    edgeOkF 18 [] (M2 i) (E i) 13 S0 [] && writesWithin S0 [])] &&
  (M2 i).dirty.all (covS [] (M2 i) (E i))

/-- `E i`: the key's entry, then a new root or the climb; the capacity `2^64 - 1` leaf (through
`.LBB188_216` to the cut `.LBB188_224`) unchecked: `step_e` proves it dead. -/
def eChk (i : Nat) : Bool :=
  walkOk (run code jt ecuts (E i).i (E i).S)
    [([(c97, true)], .at label_224Offset, fun _ => true),
     ([(cpar, true), (c97, false)], .at NR.i, fun S1 =>
       edgeOkF 18 (σNR i) (E i) NR 11 S1 (wLim S1) && decide (EndW i S1 (wLim S1)) &&
       ((E i).dirty ++ wLim S1).all (covS (σNR i) (E i) NR)),
     ([(cpar, false), (c97, false)], .at Cl.i, fun S2 =>
       edgeOkF 18 (σCl i) (E i) Cl 11 S2 (wLim S2) && decide (EndW i S2 (wLim S2)) &&
       ((E i).dirty ++ wLim S2).all (covS (σCl i) (E i) Cl))]

theorem sa_ok : ∀ i < 12, saChk i = true := by heavy_decide

theorem sb_ok : ∀ i < 12, sbChk i = true := by heavy_decide

theorem c1_ok : ∀ i < 12, c1Chk i = true := by heavy_decide

theorem c2_ok : ∀ i < 12, c2Chk i = true := by heavy_decide

theorem m1_ok : ∀ i < 12, sidx i < sxlen i → m1Chk i = true := by heavy_decide

theorem m2_ok : ∀ i < 12, sidx i < sxlen i → m2Chk i = true := by heavy_decide

theorem e_ok : ∀ i < 12, eChk i = true := by heavy_decide

/-! ## The steps, for every key's index -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {Sr : Nat}

theorem sa_reach (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11) :
    r.Reach S (SA i) (PSA rt r cj w i) fun st => PnStop st ∨ r.In S (SB i) (SP rt r cj w QSB) st := by
  intro g st hA
  have h := sa_ok i (by omega)
  simp only [saChk, Bool.and_eq_true] at h
  obtain ⟨S0, S1, hw, h0, h1⟩ := walkOk2 h.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  exact sa_step hr hS hw h0 (edgeOk2_of_edgeOkF h1.1) h1.2 h.2 hA

theorem sb_reach (hr : r.Ok rt S) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec rt Sr)
    {cj w i : Nat} (hi : i ≤ 11) :
    r.Reach S (SB i) (SP rt r cj w QSB) (r.In S (C1 i) (SP rt r cj w (QC1 i))) := by
  obtain ⟨S0, hw, h⟩ := walkOk1 (sb_ok i (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨ok, ww, hl, cov, rsp0, rdi0, rsi0, rdx0, l11, w0, wl⟩ := h
  exact step_sb hr hS hSr hcpy hi hw ok ww hl cov rsp0 rdi0 rsi0 rdx0 l11 w0 wl

theorem c1_reach (hr : r.Ok rt S) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec rt Sr)
    {cj w i : Nat} (hi : i ≤ 11) :
    r.Reach S (C1 i) (SP rt r cj w (QC1 i)) (r.In S (C2 i) (SP rt r cj w (QC2 i))) := by
  obtain ⟨S0, hw, h⟩ := walkOk1 (c1_ok i (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨ok, ww, hl, cov, rsp0, rdi0, rsi0, rdx0, l11, l12⟩ := h
  exact step_c1 hr hS hSr hcpy hi hw ok ww hl cov rsp0 rdi0 rsi0 rdx0 l11 l12

theorem m1_reach (hr : r.Ok rt S) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) (hmv : MemmoveSpec rt Sr)
    {cj w i : Nat} (hi : i ≤ 11) (hlt : sidx i < sxlen i) :
    r.Reach S (M1 i) (SP rt r cj w (QM1 i)) (r.In S (M2 i) (SP rt r cj w (QM2 i))) := by
  obtain ⟨S0, hw, h⟩ := walkOk1 (m1_ok i (by omega) hlt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨ok, ww, hl, cov, rsp0, rdi0, rsi0, rdx0, l11, l12⟩ := h
  exact step_m1 hr hS hSr hmv hi hlt hw ok ww hl cov rsp0 rdi0 rsi0 rdx0 l11 l12

theorem m2_reach (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11)
    (hlt : sidx i < sxlen i) :
    r.Reach S (M2 i) (SP rt r cj w (QM2 i)) (r.In S (E i) (SP rt r cj w (QM2 i))) := by
  have h := m2_ok i (by omega) hlt
  simp only [m2Chk, Bool.and_eq_true] at h
  obtain ⟨S0, hw, h0⟩ := walkOk1 h.1
  simp only [Bool.and_eq_true] at h0
  exact step_m2 hr hS hw (edgeOk2_of_edgeOkF h0.1) h0.2 h.2

/-- **`C2 i` to `E i`**, through the `memmove`s when the key is not its half's last. -/
theorem c2_reach (hr : r.Ok rt S) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) (hmv : MemmoveSpec rt Sr)
    {cj w i : Nat} (hi : i ≤ 11) :
    r.Reach S (C2 i) (SP rt r cj w (QC2 i)) (r.In S (E i) (SP rt r cj w (QM2 i))) := by
  have h := c2_ok i (by omega)
  unfold c2Chk at h
  by_cases hlt : sidx i < sxlen i
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨S0, hw, h⟩ := walkOk1 h
    simp only [lenW, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨ok, ww, hl, cov, rsp0, rdi0, rsi0, rdx0, l11, l12, wl⟩ := h
    intro g st hA
    refine Eventually.bind (step_c2m hr hS hSr hmv hi hlt hw ok ww hl cov rsp0 rdi0 rsi0 rdx0 l11
      l12 wl g st hA) fun st1 ⟨g1, hA1⟩ => ?_
    exact Eventually.bind (m1_reach hr hS hSr hmv hi hlt g1 st1 hA1) fun st2 ⟨g2, hA2⟩ =>
      m2_reach hr hS hi hlt g2 st2 hA2
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨S0, hw, h⟩ := walkOk1 h
    simp only [lenW, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨ok, ww, hl, cov, l11, l12, wl⟩ := h
    have heq : sidx i = sxlen i := by have := (split_nums hi).2.2.1; omega
    exact step_c2e hr hS hi heq hw (edgeOk2_of_edgeOkF ok) ww hl cov l11 l12 wl

theorem e_reach (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11) :
    r.Reach S (E i) (SP rt r cj w (QM2 i)) fun st ↦
      r.In S Cl (PC rt r cj w) st ∨ r.In S NR (PNR rt r cj w) st := by
  obtain ⟨S0, S1, S2, hw, -, h1, h2⟩ := walkOk3 (e_ok i (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact step_e hr hS hi hw (edgeOk2_of_edgeOkF h1.1.1) h1.1.2 h1.2 (edgeOk2_of_edgeOkF h2.1.1)
    h2.1.2 h2.2

/-- **A full leaf's split**, given the copies' contracts: `SA i` to the climb, a new root, or
`malloc`'s failure. -/
theorem split_leaf (hcpy : MemcpySpec rt Sr) (hmv : MemmoveSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (hS : fsz ≤ S) : SplitLeaf rt S := by
  intro r hr cj w i g st hA
  have hi : i ≤ 11 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hi, _⟩ := hA.p
    exact hi
  refine Eventually.bind (sa_reach hr hS hi g st hA) fun st1 h1 => ?_
  rcases h1 with h1 | ⟨g1, hA1⟩
  · exact .done _ (.inl h1)
  refine Eventually.bind (sb_reach hr hS hSr hcpy hi g1 st1 hA1) fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (c1_reach hr hS hSr hcpy hi g2 st2 hA2) fun st3 ⟨g3, hA3⟩ => ?_
  refine Eventually.bind (c2_reach hr hS hSr hmv hi g3 st3 hA3) fun st4 ⟨g4, hA4⟩ => ?_
  exact (e_reach hr hS hi g4 st4 hA4).mono fun _ h => .inr h

end

end

#guard_axioms split_leaf

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
