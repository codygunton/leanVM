module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldTabs
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairLoop
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldWalks

/-!
# The position rounds of `prove_layer`: the loop that folds the tables (x86-64)

`fold_loop`: from the loop's head at 9096, after `half` pairs, to 9302: the new block has the tables folded at the challenge (`localFold`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192 mul F192.toE toE_mul toE_add)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learnOk)
open ProverAsm.Contract.Prove.EntryImage (LinkOk proveImageAll)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry interp)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open Pair (den_one limb_el kept)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The elements of the code, by the names of `D`. -/
def elF (g : Nat → BitVec 64) (i : Nat) : F192 := if 24 ≤ i ∧ i < 28 then (inG g (i - 24)).add (inG g (i - 20)) else inG g i

/-- The pair folded at `b`. -/
def foldE (lo hi : LocalEntry) (b : E) : LocalEntry := ⟨interp lo.w hi.w b, interp lo.t0 hi.t0 b, interp lo.t1 hi.t1 b, interp lo.t2 hi.t2 b⟩

end

public section

variable {g : Nat → BitVec 64}

theorem den_D (g : Nat → BitVec 64) (i : Nat) : den (limbN (elF g)) (D i) = limbN (elF g) i := by
  have hk : i % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold D
  split
  · rename_i h
    have e1 : i - 72 = 3 * (i / 3 - 24) + i % 3 := by omega
    have e2 : i - 60 = 3 * (i / 3 - 20) + i % 3 := by omega
    have h1 : elF g (i / 3 - 24) = inG g (i / 3 - 24) := ite_eq_right (by omega)
    have h2 : elF g (i / 3 - 20) = inG g (i / 3 - 20) := ite_eq_right (by omega)
    have h3 : elF g (i / 3) = (inG g (i / 3 - 24)).add (inG g (i / 3 - 20)) := ite_eq_left (by omega)
    rw [den_v, den_one, e1, e2, limbN_at _ hk, limbN_at _ hk, h1, h2, ← limb_add, limb_el _ rfl, h3]
  · exact den_one _ _

theorem limbN_in (g : Nat → BitVec 64) {i : Nat} (hi : i < 72) : limbN (elF g) i = g (100 + i) := by
  have e : elF g (i / 3) = inG g (i / 3) := ite_eq_right (by omega)
  unfold limbN limb
  rw [e]
  unfold inG
  split
  · exact congrArg g (show 100 + 3 * (i / 3) = 100 + i by omega)
  · split
    · exact congrArg g (show 101 + 3 * (i / 3) = 100 + i by omega)
    · exact congrArg g (show 102 + 3 * (i / 3) = 100 + i by omega)

theorem look_nil {g : Nat → BitVec 64} : ∀ j l, look [] j = some l → g j = den (limbN (elF g)) l := fun j l hj ↦ by
  unfold look at hj
  split at hj
  · rename_i hc
    cases hj
    rw [den_one, limbN_in g (by omega)]
    exact congrArg g (by omega)
  · cases hj

/-- **The new entry's words at the code's end.** -/
theorem out_ghost {g5 : Nat → BitVec 64} (ht : ∀ j l, look e9299 j = some l → g5 j = den (limbN (elF g)) l) {j n : Nat} (hj : j < 4) (hn : n < 3) :
    g5 (gr (3 * j + n)) = limb ((inG g j).add (mul (inG g 9) ((inG g j).add (inG g (j + 4))))) n := by
  have := List.all_eq_true.mp (tabs_end foldTabs 9 rfl) (3 * j + n) (List.mem_range.mpr (by omega))
  split at this
  · rename_i l hl
    rw [ht _ _ hl, sameT_sound (den_D g) this]
    unfold outT
    rw [show (3 * j + n) / 3 = j by omega, show (3 * j + n) % 3 = n by omega, den_v, den_redT _ _ hn, sumE_one, sumE_one, limbN_at _ hn, limb_add]
    have h1 : elF g j = inG g j := ite_eq_right (by omega)
    have h2 : elF g 9 = inG g 9 := rfl
    have h3 : elF g (24 + j) = (inG g j).add (inG g (j + 4)) := by
      unfold elF
      rw [ite_eq_left (by omega), show 24 + j - 24 = j by omega, show 24 + j - 20 = j + 4 by omega]
    rw [h1, h2, h3]
  · cases this

end

@[expose] public section

/-- The ghosts that the loop keeps. -/
def keptF (j : Nat) : Prop := (j < 100 ∨ 124 ≤ j ∧ j < 130) ∧ j ≠ 18 ∧ j ≠ 55 ∧ j ≠ 70 ∧ j ≠ 71

/-- **At the fold loop's end, or inside it after `p` pairs** of the tables `t` at the ghost `54`, the new tables at the ghost `60`; the loop started with the memory `d0` and the ghosts `g0`. -/
structure HE [Kraken.Labels] (c : LCall) (x : Rx) (b : E) (t : Array LocalEntry) (half : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : x.Run c d
  df : d.df = false
  low : ∀ j, keptF j → g j = g0 j
  new : ∀ q < p, EntryAt d.dmem (g0 60 + BitVec.ofNat 64 (96 * q)) (foldE (t.getD (2 * q) zeroEntry) (t.getD (2 * q + 1) zeroEntry) b)
  ch : SameOutside d0 d.dmem fun q ↦ InRange c.l 74480 q ∨ InRange (g0 60) (96 * half) q

/-- At the loop's head. -/
structure HF [Kraken.Labels] (c : LCall) (x : Rx) (b : E) (t : Array LocalEntry) (half : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends HE c x b t half d0 g0 p g d where
  off : g 55 = BitVec.ofNat 64 (96 * p)

/-- **What the loop needs**: the tables and the new block are two blocks of the run. -/
structure HypF [Kraken.Labels] (c : LCall) (x : Rx) (b : E) (t : Array LocalEntry) (half : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) : Prop where
  size : t.size = 2 * half
  small : 192 * half < 2 ^ 63
  blk : ∃ s ∈ x.bl, s.1 = g0 54 ∧ 192 * half ≤ s.2 ∧ ∃ s' ∈ x.bl, s'.1 = g0 60 ∧ 96 * half ≤ s'.2 ∧ s ≠ s'
  tab : TabAt d0 (g0 54) t
  chal : inG g0 9 = toF b
  stop : g0 59 = BitVec.ofNat 64 (96 * half)

end

section

def σI : List (Nat × Sym) := [(18, .label Pair.tabL), (70, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 55) (.lit 2))), (71, .bin .add .W64 (.var 60) (.var 55))]

theorem kI : edgeT σI c9096 c9096' 1 c9096.S [] alP [alignFact 3 16] = true := by decide +kernel

theorem lI : learnOk c9096' pairW = true := by decide +kernel

/-- The ghosts of the next head, and of the end. -/
noncomputable def σN : List (Nat × Sym) := mkσG 54 c9096 w9299.S0
noncomputable def σE : List (Nat × Sym) := mkσG 54 c9302 w9299.S0

theorem kN : edgeT σN c9299 c9096 1 w9299.S0 limF [] [] = true := by decide +kernel

theorem kE : edgeT σE c9299 c9302 1 w9299.S0 limF [] [] = true := by decide +kernel

def keepsC (σ : List (Nat × Sym)) : Bool := (List.range 130).all fun j ↦ (decide (100 ≤ j) && decide (j < 124)) || j == 55 || decide (sv σ j = .var j)

theorem kkN : keepsC σN = true ∧ sv σN 55 = .bin .add .W64 (.lit 96) (.var 55) := by decide +kernel

theorem kkE : keepsC σE = true := by decide +kernel

theorem pairW_known : pairW.all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c9096P.S.known)) = true := by decide +kernel

theorem out_known : (List.range 12).all (fun i ↦ decide (⟨2, 8 * i, 8, .var (gr i)⟩ ∈ c9299.S.known)) = true := by decide +kernel

end

public section

variable [Host] {k : Nat} {c : LCall} {x : Rx} {b : E} {t : Array LocalEntry} {half : Nat} {d0 : DataMem} {g0 g : Nat → BitVec 64} {st : MachineState} {p : Nat}

/-- **The code of a pair.** -/
theorem fold_code (hp : Placed code k) (he : LEntry c) {dd : DataMem} {g1 : Nat → BitVec 64} (ho : ∀ a, InRange (g1 71) 96 a → Own c x.bl a)
    (hA : TAt k c c9096P (PT c x (elF g1) 71 96 dd g1 []) g st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ g', TAt k c c9299 (PT c x (elF g1) 71 96 dd g1 e9299) g' st') st := by
  have hD := den_D g1
  refine (hA.stage hp he hD ho (by decide) w9096 s9108 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9108 s9122 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9122 s9155 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9155 s9169 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9169 s9195 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9195 s9219 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9219 s9243 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (hA.stage hp he hD ho (by decide) w9243 s9263 (by decide)).bind fun st ⟨g, hA⟩ ↦ ?_
  exact hA.stage hp he hD ho (by decide) w9263 s9299 (by decide)

/-- The ghosts of the elements `lo`, `hi` and of the challenge. -/
@[expose] def InF (g1 : Nat → BitVec 64) (lo hi : LocalEntry) (b : E) : Prop :=
  (inG g1 0 = toF lo.w ∧ inG g1 1 = toF lo.t0 ∧ inG g1 2 = toF lo.t1 ∧ inG g1 3 = toF lo.t2) ∧ (inG g1 4 = toF hi.w ∧ inG g1 5 = toF hi.t0 ∧ inG g1 6 = toF hi.t1 ∧ inG g1 7 = toF hi.t2) ∧ inG g1 9 = toF b

/-- **The entries of a pair get their ghosts.** -/
theorem fold_enter (he : LEntry c) (hl : LinkOk proveImageAll) (H : HypF c x b t half d0 g0) (hph : p < half) (hA : TAt k c c9096 (HF c x b t half d0 g0 p) g st) :
    ∃ g1, TAt k c c9096P (fun _ _ ↦ True) g1 st ∧ (∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → j ≠ 71 → g1 j = g j) ∧ g1 71 = g0 60 + BitVec.ofNat 64 (96 * p) ∧
      InF g1 (t.getD (2 * p) zeroEntry) (t.getD (2 * p + 1) zeroEntry) b := by
  obtain ⟨s, hs, hs1, hs2, s', hs', hs1', hs2', hss⟩ := H.blk
  have hP := hA.p
  have hsm := H.small
  have g54 : g 54 = s.1 := (hP.low 54 (by unfold keptF; decide)).trans hs1.symm
  have g60 : g 60 = s'.1 := (hP.low 60 (by unfold keptF; decide)).trans hs1'.symm
  -- The regions: the two entries, the new one, the reduction's table.
  let E := c9096.envAt k g st.data
  have hw := hP.run.blk he hs (o := 192 * p) (n := 192) (by decide) (by omega)
  have hw' := hP.run.blk he hs' (o := 96 * p) (n := 96) (by decide) (by omega)
  obtain ⟨r1, r2, r3, r4⟩ := hP.run.redTab he hl
  have v18 : gOf σI E 18 = addrOf ".LCPI228_3" := rfl
  have v70 : gOf σI E 70 = s.1 + BitVec.ofNat 64 (192 * p) := by
    show g 54 + g 55 * 2#64 = _
    rw [g54, hP.off, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]
    exact congrArg (s.1 + BitVec.ofNat 64 ·) (by omega)
  have v71 : gOf σI E 71 = s'.1 + BitVec.ofNat 64 (96 * p) := by
    show g 60 + g 55 = _
    rw [g60, hP.off]
  have vlow : ∀ j, j ≠ 18 → j ≠ 70 → j ≠ 71 → gOf σI E j = g j := fun j h1 h2 h3 ↦ gOf_ne fun q hq ↦ by
    simp only [σI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hf1 : Fixed (blank c) 74472 (gOf σI E) := hA.fixed.of_low fun j hj ↦ vlow j (by omega) (by omega) (by omega)
  have hrf : (addrOf ".LCPI228_3", 16) ∈ proveImageAll.fixed := red_fixed
  have hr1 : RegsAt c st.data c9096' (gOf σI E) := by
    refine RegsAt.of (rs := [(70, 192), (71, 96), (18, 16)]) (wr := [(71, 96)]) rfl (by decide) (by decide) (fun e he' ↦ ?_) fun e he' e' hee hne q hq ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl
      · show Reg1 c.dc st.data (gOf σI E 70, 192)
        rw [v70]; exact hw.1
      · show Reg1 c.dc st.data (gOf σI E 71, 96)
        rw [v71]; exact hw'.1
      · exact r1
    · rw [List.mem_singleton] at he'
      subst he'
      have hq : InRange (gOf σI E 71) 96 q := hq
      rw [v71] at hq
      have hq' := hw'.2 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hee
      rcases hee with rfl | rfl | rfl
      · show ¬InRange (gOf σI E 70) 192 q
        rw [v70]
        exact fun h ↦ hP.run.apart hs hs' hss (hw.2 q h) hq'
      · exact absurd rfl hne
      · exact fun h ↦ hP.run.img_blk he ⟨_, hrf, h⟩ hs' hq'
  have hA1 : TAt k c c9096' (fun g' _ ↦ ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → j ≠ 71 → g' j = g j) (gOf σI E) st :=
    hA.edge (B := c9096') he hA.m hA.pc kI (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      simp only [alP, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show gOf σI E 54 + gOf σI E 55 * 2#64 = gOf σI E 70 + 0#64
        rw [BitVec.add_zero]; rfl
      · show gOf σI E 60 + gOf σI E 55 = gOf σI E 71 + 0#64
        rw [BitVec.add_zero]; rfl
      · exact (BitVec.add_zero _).symm) (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      show ((gOf σI E 18 + 0#64) &&& 15#64).toNat < 1
      rw [v18, BitVec.add_zero, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega) fun j _ h1 h2 h3 ↦ vlow j h1 h2 h3
  obtain ⟨g1, hA2, hg1⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) pairW hA1 lI fun g' hg' j hj h1 h2 h3 ↦ (hg' j fun w hw e ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    have e : j = 100 + i := e
    omega).trans (vlow j h1 h2 h3)
  have hP2 : ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → j ≠ 71 → g1 j = g j := hA2.p
  have gne : ∀ j, j < 100 → g1 j = gOf σI E j := fun j hj ↦ hg1 j fun w hw e ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have e : j = 100 + i := e
    omega
  have hA3 : TAt k c c9096P _ g1 st := TAt.know (A := c9096L) hA2 (ws := tabW) fun w hw i hi ↦ by
    have hb2' : (c9096L.envAt k g1 st.data).base 3 = addrOf ".LCPI228_3" := (gne 18 (by decide)).trans v18
    rcases List.mem_cons.mp hw with rfl | hw
    · show st.data.dmem.get? ((c9096L.envAt k g1 st.data).base 3 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb2', Nat.zero_add]; exact r3 i hi
    · rw [List.mem_singleton] at hw
      subst hw
      show st.data.dmem.get? ((c9096L.envAt k g1 st.data).base 3 + BitVec.ofNat 64 (8 + i)) = _
      rw [hb2']; exact r4 i hi
  -- The ghosts are the entries' elements.
  have hnw : s.1.toNat + s.2 ≤ 2 ^ 64 := (hP.run.frame.2.2.1.2.2 s (hP.run.blocks s hs).1).2.1
  have hnw' : s'.1.toNat + s'.2 ≤ 2 ^ 64 := (hP.run.frame.2.2.1.2.2 s' (hP.run.blocks s' hs').1).2.1
  have hnewB : ∀ q, InRange (g0 60) (96 * half) q → InRange s'.1 s'.2 q := fun q hq ↦ by
    rw [← hs1'] at hq
    unfold InRange at hq ⊢
    omega
  have hsame : ∀ q, InRange s.1 s.2 q → st.data.dmem.get? q = d0.get? q := fun q hq ↦ hP.ch q fun hf ↦ hf.elim (fun hf ↦ (hP.run.block_off he hs hq).1 (frame_ret he hf))
    fun hf ↦ hP.run.apart hs hs' hss hq (hnewB q hf)
  have hbs : (c9096P.envAt k g1 st.data).base 1 = s.1 + BitVec.ofNat 64 (192 * p) := (gne 70 (by decide)).trans v70
  have hkn : ∀ i < 24, ∀ o < 8, st.data.dmem.get? (s.1 + BitVec.ofNat 64 (192 * p + 8 * i + o)) = some (Sym.byteOf (g1 (100 + i)) o) := fun i hi o ho ↦ by
    have hm : (1, 8 * i, 100 + i) ∈ pairW := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have := hA3.m.known _ (of_decide_eq_true (List.all_eq_true.mp pairW_known _ hm)) o ho
    rw [show (c9096P.envAt k g1 st.data).base 1 = _ from hbs, BitVec.add_assoc, ← BitVec.ofNat_add, show 192 * p + (8 * i + o) = 192 * p + 8 * i + o by omega] at this
    exact this
  have hsz := H.size
  have hent : ∀ q < 2, EntryAt st.data.dmem (s.1 + BitVec.ofNat 64 (192 * p + 96 * q)) (t.getD (2 * p + q) zeroEntry) := fun q hq ↦ by
    have := H.tab (2 * p + q) (by omega)
    rw [← hs1, show 96 * (2 * p + q) = 192 * p + 96 * q by omega] at this
    exact this.congr fun i hi ↦ hsame _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ (by omega))
  have hin : ∀ {q j : Nat} {y : LeanVM.Parameters.E}, q < 2 → j < 4 → ElemAt st.data.dmem (s.1 + BitVec.ofNat 64 (192 * p + 96 * q) + BitVec.ofNat 64 (24 * j)) y → inG g1 (4 * q + j) = toF y := fun {q j y} hq hj hy ↦
    elem_ghost hy fun n hn o ho ↦ by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 192 * p + 96 * q + (24 * j + (8 * n + o)) = 192 * p + 8 * (3 * (4 * q + j) + n) + o by omega]
      rw [hkn _ (by omega) o ho, show 100 + (3 * (4 * q + j) + n) = 100 + 3 * (4 * q + j) + n by omega]
  have h0 := (hent 0 (by decide)).el
  have h1 := (hent 1 (by decide)).el
  have hk9 : inG g1 9 = toF b := by
    rw [← H.chal]
    show (⟨g1 127, g1 128, g1 129⟩ : F192) = ⟨g0 127, g0 128, g0 129⟩
    rw [hP2 127 (by omega) (by omega) (by omega) (by omega), hP2 128 (by omega) (by omega) (by omega) (by omega), hP2 129 (by omega) (by omega) (by omega) (by omega),
      hP.low 127 (by unfold keptF; decide), hP.low 128 (by unfold keptF; decide), hP.low 129 (by unfold keptF; decide)]
  have v71' : g1 71 = s'.1 + BitVec.ofNat 64 (96 * p) := (gne 71 (by decide)).trans v71
  exact ⟨g1, hA3.facts trivial, hP2, by rw [v71', hs1'],
    ⟨hin (q := 0) (j := 0) (by decide) (by decide) h0.1, hin (q := 0) (j := 1) (by decide) (by decide) h0.2.1, hin (q := 0) (j := 2) (by decide) (by decide) h0.2.2.1, hin (q := 0) (j := 3) (by decide) (by decide) h0.2.2.2⟩,
    ⟨hin (q := 1) (j := 0) (by decide) (by decide) h1.1, hin (q := 1) (j := 1) (by decide) (by decide) h1.2.1, hin (q := 1) (j := 2) (by decide) (by decide) h1.2.2.1, hin (q := 1) (j := 3) (by decide) (by decide) h1.2.2.2⟩, hk9⟩

/-- **The new entry.** -/
theorem fold_entry {g1 g5 : Nat → BitVec 64} {st5 : MachineState} {lo hi : LocalEntry} {d1 : DataMem} (v71' : g1 71 = g0 60 + BitVec.ofNat 64 (96 * p)) (hin : InF g1 lo hi b)
    (hA5 : TAt k c c9299 (PT c x (elF g1) 71 96 d1 g1 e9299) g5 st5) : EntryAt st5.data.dmem (g0 60 + BitVec.ofNat 64 (96 * p)) (foldE lo hi b) := by
  have hP5 := hA5.p
  have hgr : ∀ j < 4, ElemAt st5.data.dmem ((g0 60) + BitVec.ofNat 64 (96 * p) + BitVec.ofNat 64 (24 * j)) ((inG g1 j).add (mul (inG g1 9) ((inG g1 j).add (inG g1 (j + 4))))).toE := fun j hj ↦
    elem_mem (w := fun n ↦ g5 (gr (3 * j + n))) (fun n hn ↦ out_ghost hP5.tab hj hn) fun n hn o ho ↦ by
      have hk := hA5.m.known _ (of_decide_eq_true (List.all_eq_true.mp out_known (3 * j + n) (List.mem_range.mpr (by omega)))) o ho
      have hb2 : (c9299.envAt k g5 st5.data).base 2 = (g0 60) + BitVec.ofNat 64 (96 * p) := (hP5.low 71 (by decide)).trans v71'
      rw [show (c9299.envAt k g5 st5.data).base 2 = _ from hb2] at hk
      rw [BitVec.add_assoc ((g0 60) + _), ← BitVec.ofNat_add, show 24 * j + (8 * n + o) = 8 * (3 * j + n) + o by omega]
      exact hk
  have e : ∀ {lo hi : LeanVM.Parameters.E} {j : Nat}, inG g1 j = toF lo → inG g1 (j + 4) = toF hi → ((inG g1 j).add (mul (inG g1 9) ((inG g1 j).add (inG g1 (j + 4))))).toE = interp lo hi b := fun h h' ↦ by
    rw [h, h', hin.2.2, toE_add, toE_mul, toE_add]; rfl
  have q0 := hgr 0 (by decide)
  rw [e hin.1.1 hin.2.1.1,
    show (g0 60) + BitVec.ofNat 64 (96 * p) + BitVec.ofNat 64 (24 * 0) = (g0 60) + BitVec.ofNat 64 (96 * p) from BitVec.add_zero _] at q0
  have q1 := hgr 1 (by decide)
  rw [e hin.1.2.1 hin.2.1.2.1] at q1
  have q2 := hgr 2 (by decide)
  rw [e hin.1.2.2.1 hin.2.1.2.2.1] at q2
  have q3 := hgr 3 (by decide)
  rw [e hin.1.2.2.2 hin.2.1.2.2.2] at q3
  exact ⟨q0, q1, q2, q3⟩

/-- **What the last leaf of a pair leaves.** -/
private theorem fold_out (he : LEntry c) (H : HypF c x b t half d0 g0) (hph : p < half) {g1 g5 : Nat → BitVec 64} {st5 st6 : MachineState} {σ : List (Nat × Sym)} (hP : HE c x b t half d0 g0 p g st.data)
    (hP2 : ∀ j, (j < 100 ∨ 124 ≤ j) → j ≠ 18 → j ≠ 70 → j ≠ 71 → g1 j = g j) (v71' : g1 71 = g0 60 + BitVec.ofNat 64 (96 * p))
    (hA5 : TAt k c c9299 (PT c x (elF g1) 71 96 st.data.dmem g1 e9299) g5 st5) (hnewE : EntryAt st5.data.dmem (g0 60 + BitVec.ofNat 64 (96 * p)) (foldE (t.getD (2 * p) zeroEntry) (t.getD (2 * p + 1) zeroEntry) b))
    (hm : Match (c9299.envAt k g5 st5.data) w9299.S0 st6.data) (hk : keepsC σ = true) : HE c x b t half d0 g0 (p + 1) (gOf σ (c9299.envAt k g5 st5.data)) st6.data := by
  have hP5 := hA5.p
  obtain ⟨s, hs, hs1, hs2, s', hs', hs1', hs2', hss⟩ := H.blk
  have hsm := H.small
  have hnw' : s'.1.toNat + s'.2 ≤ 2 ^ 64 := (hP.run.frame.2.2.1.2.2 s' (hP.run.blocks s' hs').1).2.1
  rw [← hs1'] at v71' hnewE
  have hsub : ∀ q, InRange (g1 71) 96 q → InRange (g0 60) (96 * half) q := fun q hq ↦ by
    rw [v71'] at hq
    rw [← hs1']
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ (by omega)
  obtain ⟨hR, hS, -, hdf⟩ := hA5.leaf he hP5.run hm (by decide) (lim := [(0, 48, 1504)]) (by decide) (by decide +kernel) fun q ⟨w, hw, _⟩ ↦ by
    have : [(0, 48, 1504)].filter (fun q : Nat × Nat × Nat ↦ q.1 != 0) = [] := by decide
    rw [this] at hw; cases hw
  have hfr : ∀ q, InLim (c9299.envAt k g5 st5.data) [(0, 48, 1504)] q → InRange c.l 74480 q := fun q ⟨w, hw, b', sz, hb', q1, q2⟩ ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    have hb' : (c9299.regions g5)[0]? = some (b', sz) := hb'
    rw [reg0 hA5.fixed (by decide)] at hb'
    cases hb'
    unfold InRange
    bv_omega
  have hoff : ∀ q, InRange s'.1 s'.2 q → st6.data.dmem.get? q = st5.data.dmem.get? q := fun q hq ↦ hS q fun hf ↦ (hP5.run.block_off he hs' hq).1 (frame_ret he (hfr q hf))
  refine ⟨hR, hdf.trans hP5.df, fun j hj ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hj1, hj2, hj3, hj4, hj5⟩ := hj
    have := List.all_eq_true.mp hk j (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hsv : sv σ j = .var j := this.resolve_left (by omega)
    unfold gOf
    rw [hsv]
    exact (hP5.low j (by omega)).trans ((hP2 j (by omega) hj2 hj4 hj5).trans (hP.low j ⟨hj1, hj2, hj3, hj4, hj5⟩))
  · have hin6 : ∀ i < 96, InRange s'.1 s'.2 (s'.1 + BitVec.ofNat 64 (96 * q) + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ (by omega)
    rw [← hs1']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · have := hP.new q hq
      rw [← hs1'] at this
      refine this.congr fun i hi ↦ (hoff _ (hin6 i hi)).trans (hP5.ch _ fun hf ↦ hf.elim (fun hf ↦ (hP5.run.block_off he hs' (hin6 i hi)).1 (frame_ret he hf)) fun hf ↦ ?_)
      rw [v71', BitVec.add_assoc, ← BitVec.ofNat_add] at hf
      unfold InRange at hf
      have e : (s'.1 + BitVec.ofNat 64 (96 * q + i)).toNat = s'.1.toNat + (96 * q + i) := toNat_add_ofNat _ _ (by omega)
      have e' : (s'.1 + BitVec.ofNat 64 (96 * p)).toNat = s'.1.toNat + 96 * p := toNat_add_ofNat _ _ (by omega)
      rw [BitVec.toNat_sub, e, e'] at hf
      omega
    · exact hnewE.congr fun i hi ↦ hoff _ (hin6 i hi)
  · refine (hP.ch.trans (hP5.ch.trans hS)).mono fun q hq ↦ ?_
    rcases hq with hq | (hq | hq) | hq
    · exact hq
    · exact .inl hq
    · exact .inr (hsub q hq)
    · exact .inl (hfr q hq)

/-- **One pair.** -/
theorem fold_step (hp : Placed code k) (he : LEntry c) (hl : LinkOk proveImageAll) (H : HypF c x b t half d0 g0) (hph : p < half)
    (hA : TAt k c c9096 (HF c x b t half d0 g0 p) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (p + 1 < half ∧ TAt k c c9096 (HF c x b t half d0 g0 (p + 1)) g' st') ∨ (p + 1 = half ∧ TAt k c c9302 (HE c x b t half d0 g0 (p + 1)) g' st')) st := by
  have hP := hA.p
  have hsm := H.small
  obtain ⟨g1, hA3, hP2, v71', hin⟩ := fold_enter he hl H hph hA
  have hown : ∀ a, InRange (g1 71) 96 a → Own c x.bl a := fun a ha ↦ by
    obtain ⟨-, -, -, -, s', hs', hs1', hs2', -⟩ := H.blk
    rw [v71', ← hs1'] at ha
    exact .inr ⟨s', hs', (hP.run.blk he hs' (o := 96 * p) (n := 96) (by decide) (by omega)).2 a ha⟩
  refine (fold_code hp he hown (hA3.facts ⟨hP.run, hP.df, fun _ _ ↦ rfl, look_nil, SameOutside.refl _ _⟩)).bind fun st5 ⟨g5, hA5⟩ ↦ ?_
  have hP5 := hA5.p
  have hcond : ((SBool.cmp .eq .W64 (.var 59) (.bin .add .W64 (.lit 96) (.var 55))).not).eval (c9299.envAt k g5 st5.data) = decide (¬ 96 * half = 96 + 96 * p) := by
    refine nv_not (nv_eq ?_ (nv_add (nv_lit 96) ?_) (by omega) (by omega))
    · show g5 59 = _
      rw [hP5.low 59 (by decide), hP2 59 (by omega) (by omega) (by omega) (by omega), hP.low 59 (by unfold keptF; decide)]; exact H.stop
    · show g5 55 = _
      rw [hP5.low 55 (by decide), hP2 55 (by omega) (by omega) (by omega) (by omega), hP.off]
  have hnewE := fold_entry v71' hin hA5
  refine hA5.walk hp w9299 ⟨trivial, trivial, trivial⟩ ⟨fun st6 ⟨hm, hc, hpc⟩ ↦ ?_, fun st6 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := of_decide_eq_true (hcond.symm.trans hc.1)
    refine .done _ ⟨_, .inl ⟨by omega, hA5.edge (B := c9096) he hm hpc kN (fresh2_none (by decide)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨fold_out he H hph hP.toHE hP2 v71' hA5 hnewE hm kkN.1, ?_⟩⟩⟩
    unfold gOf
    rw [kkN.2]
    show 96#64 + g5 55 = _
    rw [hP5.low 55 (by decide), hP2 55 (by omega) (by omega) (by omega) (by omega), hP.off, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  · have hne := of_decide_eq_false (hcond.symm.trans hc.1)
    exact .done _ ⟨_, .inr ⟨by omega, hA5.edge (B := c9302) he hm hpc kE (fresh2_none (by decide)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fold_out he H hph hP.toHE hP2 v71' hA5 hnewE hm kkE)⟩⟩

/-- **The loop.** -/
theorem fold_loop (hp : Placed code k) (he : LEntry c) (hl : LinkOk proveImageAll) (H : HypF c x b t half d0 g0) :
    ∀ n {p g st}, half = p + 1 + n → TAt k c c9096 (HF c x b t half d0 g0 p) g st → Eventually (step1 Host.exe) (fun st' ↦ ∃ g', TAt k c c9302 (HE c x b t half d0 g0 half) g' st') st
  | 0, p, g, st, hn, hA => (fold_step hp he hl H (by omega) hA).mono fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ ⟨g', h.1 ▸ h.2⟩
  | n + 1, p, g, st, hn, hA => (fold_step hp he hl H (by omega) hA).bind fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ fold_loop hp he hl H n (p := p + 1) (by omega) h.2) fun h ↦ absurd h.1 (by omega)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold.fold_loop
