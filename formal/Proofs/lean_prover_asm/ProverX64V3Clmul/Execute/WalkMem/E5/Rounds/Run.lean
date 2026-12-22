module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.WalksH
public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.WalksM
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Find.Steps

/-!
# `walk::<Mem>`'s inlined `keccak_f` on the machine (x86-64)

`rounds_run`: from directive 4237 of `walk::<Mem>` (after the lanes' push on `keccak_steps`), with
the lanes `a` in the frame's slots `752 + 8 i` and the round constants at their label
(`RoundsPre`), the machine reaches directive 4718 with the slots `keccakF1600 a`, RSP and the
direction flag kept, memory changed only in the frame's ranges `lim0` (`RoundsPost`).

The run, by its cuts (`Rounds.node`): `pre`'s walk to the loop's head (`entry_edge`), then from
each cut the walk to the next, a round further (`round_edge`), until the last turn's second round
leaves the loop (`exit_edge`); `Cfg.spec` chains them by the rounds left.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Keccak.X64 ProverAsm.Runtime
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open ProverX64V3Clmul.Execute.ExecuteMem (code)
open ProverX64V3Clmul.Execute.WalkMem (jt)

@[expose] public section

/-- The round constants' address. -/
abbrev rcAt [Kraken.Labels] : BitVec 64 := addrOf keccakRcLabel

/-- **At directive 4237**, the lanes `a`: the frame's 2696 bytes from `R - 8` and the round
constants' 192 data memory that does not wrap, apart; the constants in place; the lanes in the
slots `752 + 8 i`. -/
structure RoundsPre [Kraken.Labels] (m : MachineData) (a : KeccakState) : Prop where
  frame : Mapped m.dmem (rspOf m - 8#64) 2696
  frameNoWrap : NoWrap (rspOf m - 8#64) 2696
  rc : Mapped m.dmem rcAt 192
  rcNoWrap : NoWrap rcAt 192
  apart : Apart (rspOf m - 8#64) 2696 rcAt 192
  rcWords : ∀ i (h : i < keccakRC.length), WordAt m.dmem (rcAt + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat
  lanes : ∀ i (h : i < 25), WordAt m.dmem (rspOf m - 8#64 + BitVec.ofNat 64 (760 + 8 * i)) 8 a[i].toNat

/-- The frame's bytes the loop writes, from the frame's base `b` (`R - 8`). -/
def Wr (b a : BitVec 64) : Prop := ∃ q ∈ lim0, b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2

/-- **At directive 4718**: RSP and the direction flag kept; the slots `752 + 8 i` hold
`keccakF1600 a`; memory changed only in the frame's ranges `lim0`, data memory kept. -/
def RoundsPost (m : MachineData) (a : KeccakState) (st : MachineState) : Prop :=
  rspOf st.data = rspOf m ∧ st.data.df = m.df ∧ Kept m.dmem st.data.dmem ∧
    SameOutside m.dmem st.data.dmem (Wr (rspOf m - 8#64)) ∧
    ∀ i (h : i < 25), WordAt st.data.dmem (rspOf m - 8#64 + BitVec.ofNat 64 (760 + 8 * i)) 8
      (keccakF1600 a)[i].toNat

end

/-! ## Rounds -/

public section

theorem keccakRC_length : keccakRC.length = 24 := rfl

theorem afterRounds_zero (a : KeccakState) : afterRounds a 0 = a := rfl

theorem afterRounds_succ (a : KeccakState) {j : Nat} (hj : j < 24) :
    afterRounds a (j + 1) = roundLanes (afterRounds a j) (keccakRC.getD j 0) := by
  rw [afterRounds, afterRounds, List.take_add_one, List.foldl_append,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega)]
  rfl

theorem afterRounds_24 (a : KeccakState) : afterRounds a 24 = keccakF1600 a := by
  rw [afterRounds, List.take_of_length_le (by rw [keccakRC_length]), keccakF1600_eq_foldl]

section
variable [Kraken.Labels] {E : Env}

theorem rel_lanesNF : ∀ i (h : i < 25), Rel E lanesNF[i] (lanesG E.vars)[i] := by
  intro i h
  simp only [lanesNF, lanesG, Vector.getElem_ofFn]
  rfl

/-- The model's round has, lane by lane, the round's value. -/
theorem rel_modelR {o : Nat} {rc : UInt64} (hrc : E.load 1 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) :
    ∀ i (h : i < 25), Rel E (modelR o).1[i] (roundLanes (lanesG E.vars) rc)[i] := by
  intro i h
  rw [modelR, ← round_nfOps_rc _ _ _ _ rc, ← round_u64_fst (lanesG E.vars) (lanesG E.vars) rc]
  refine round_rel (show ProverAsm.Keccak.X64.Rel E (.atom (.load 1 o 8)) rc from hrc) rel_lanesNF (fun x hx ↦ ?_) i h
  rw [← hpar]
  simp only [parNF, parG, Vector.getElem_ofFn]
  rfl

/-- **A lane whose normal form is the model's round** has the round's value. -/
theorem lane_of_nf {o : Nat} {rc : UInt64} (hrc : E.load 1 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) {s : Sym} {i : Nat} (h : i < 25)
    (hnf : NF.beq (toNF s) (modelR o).1[i] = true) :
    s.eval E = (roundLanes (lanesG E.vars) rc)[i].toBitVec := by
  rw [← eval_toNF, NF.eq_of_beq hnf]
  exact rel_modelR hrc hpar i h

/-- **A round's edge, on values**: the lanes the substitution gives are a round further, its
parities theirs. -/
theorem lanes_round {σ : List (Nat × Sym)} {o : Nat} {rc : UInt64}
    (hrc : E.load 1 o 8 = rc.toBitVec) (hpar : parG E.vars = parities u64Ops (lanesG E.vars))
    (hnf : NfOk σ o) :
    lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc ∧
      parG (gOf σ E) = parities u64Ops (lanesG (gOf σ E)) := by
  have hl : lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc := by
    apply Vector.ext
    intro i h
    simp only [lanesG, Vector.getElem_ofFn, gOf]
    rw [lane_of_nf hrc hpar h (hnf.1 i h)]
    rfl
  refine ⟨hl, ?_⟩
  rw [hl]
  apply Vector.ext
  intro x h
  simp only [parG, Vector.getElem_ofFn, gOf]
  rw [← eval_toNF, NF.eq_of_beq (hnf.2 x h), rel_parities E (rel_modelR hrc hpar) .zero x h]

/-- **A round constant at its place**: the load of the `j`th word of region 1, the round
constants' words there. -/
theorem load_rc (hb : E.base 1 = rcAt)
    (hw : ∀ i (h : i < keccakRC.length), WordAt E.mem0 (rcAt + BitVec.ofNat 64 (8 * i)) 8
      keccakRC[i].toNat) {j : Nat} (hj : j < 24) :
    E.load 1 (8 * j) 8 = (keccakRC.getD j 0).toBitVec := by
  rw [ProverX64V3Clmul.Hints.load_eq_wordOf, hb, (hw j (by rw [keccakRC_length]; exact hj)).2,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [keccakRC_length]; exact hj),
    Option.getD_some]
  exact BitVec.eq_of_toNat_eq (by simp)

end

/-! ## The machine -/

theorem cut_regions {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).regions = [(g 17, 2696), (g 18, 192)] := by
  show c.regions g = _
  rw [Cut.regions, hc]
  rfl

theorem cut_base1 {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).base 1 = g 18 := by
  simp [Env.base, cut_regions hc]

theorem mkCut_rs (i : Nat) (L : List (SLoc × Nat)) (P : List Reg64) (ctr : Option Nat) :
    (mkCut i L P ctr).rs = cutRs := rfl

/-- A cut's alias holds when ghost 18 is the round constants' address. -/
theorem alias_ok [Kraken.Labels] {i : Nat} {L : List (SLoc × Nat)} {P : List Reg64}
    {ctr : Option Nat} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (h : g 18 = rcAt) :
    ∀ q ∈ (mkCut i L P ctr).aliases, q.1.eval ((mkCut i L P ctr).env g d ret) =
      ((mkCut i L P ctr).env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [mkCut, rcAlias, List.mem_singleton] at hq
  subst hq
  show rcAt = _ + BitVec.ofInt 64 0
  rw [cut_base1 rfl, h, BitVec.ofInt_ofNat, BitVec.add_zero]

section
variable [Host] {k : Nat} {m0 : MachineData} {a : KeccakState}

/-- The frame's region of a cut, from `R - 8`. -/
theorem frame_reg {c : Cut} (hc : c.rs = cutRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} : (c.env g d ret).regions[0]? = some (g 17, 2696) := by
  rw [cut_regions hc]; rfl

/-- A write of a walk within `lim0` is in `Xr`. -/
theorem xr_of_lim {c : Cut} (hc : c.rs = cutRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {a : BitVec 64}
    (ha : Xr g a ∨ InLim (c.env g d ret) lim0 a) : Xr g' a := by
  unfold Xr
  rw [h17]
  rcases ha with ha | ⟨q, hq, b, sz, hb, h1, h2⟩
  · exact ha
  · have hq0 : q.1 = 0 := by
      simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    rw [hq0, frame_reg hc, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact ⟨q, hq, h1, h2⟩

/-- The round constants stay: the loop writes only the frame's ranges `lim0`. -/
theorem rc_kept (hpre : RoundsPre m0 a) {d : DataMem} {g : Nat → BitVec 64}
    (hf : Fixed m0 8 g) (hfr : SameOutside m0.dmem d (Xr g)) :
    ∀ i (h : i < keccakRC.length), WordAt d (rcAt + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat := by
  intro i h
  refine (hpre.rcWords i h).of_agree fun t ht ↦ hfr _ ?_
  rintro ⟨q, hq, h1, h2⟩
  have h17 : g 17 = rspOf m0 - 8#64 := hf.base_eq
  have hlim : q.2.2 ≤ 2696 := by
    simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide
  have hi : 8 * i + t < 192 := by rw [keccakRC_length] at h; omega
  have hnw := hpre.rcNoWrap
  unfold NoWrap at hnw
  have hp : (rcAt + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t).toNat = rcAt.toNat + (8 * i + t) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hap := hpre.apart
  unfold Apart at hap
  rw [h17] at h1 h2
  omega

end

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
