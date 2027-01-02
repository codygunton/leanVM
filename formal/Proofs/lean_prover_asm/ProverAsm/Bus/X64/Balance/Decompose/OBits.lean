module

public import ProverAsm.Bus.X64.Balance.Decompose.OEq
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA

/-!
# `decompose_prove`'s owned blocks: the selector's bits

`bits_leaf`: a leaf that writes the next one or two bits' slots, each bit's word and two zero words, leaves the buffer with that many more bits, and the side's other facts. `cP2_walk` (two bits a pass), `cSo_walk`
(a last one) and `cSel_walk` lead from the buffer to `eq_eval`'s result at `cE s`: the code's panics at `μ < κ` are refuted.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Mle (EqEval.EqEvalPre EqEval.EqEvalPost)
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Commit.X64.Absorb (eq_apply)

@[expose] public section

/-- What a leaf of the bits' loop writes: the frame and `m` slots. -/
def limB (m : Nat) : List (Nat × Nat × Nat) := limO ++ [(8, 0, 24 * m)]

section
variable [Kraken.Labels] {env : Env} {i : Nat} {ws : List Write} {v : Sym} {b' : BitVec 64}

/-- The bytes of two slots written. -/
theorem p2W_bytes (hw : ws = p2W ∨ ws = ⟨0, 0, 8, v⟩ :: p2W) (h : env.vars 104 = BitVec.ofNat 64 i) (hi : i < 63) (h2 : i % 2 = 0) {j l t : Nat} (hj : j < 2) (hl : l < 3) (ht : t < 8) :
    memByte env ws 8 b' (24 * j + (8 * l + t)) = some (Sym.byteOf (if l = 0 then BitVec.ofNat 64 (((env.vars 101).toNat >>> (i + j)) &&& 1) else 0#64) t) := by
  have e0 := bitLo_eval h (by omega) h2
  have e1 := bitHi_eval h hi
  have hj' : j = 0 ∨ j = 1 := by omega
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hj' with rfl | rfl
  · rw [show i + 0 = i from rfl, ← e0]
    rcases hw with rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← e1]
    rcases hw with rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The bytes of a last slot written. -/
theorem s1W_bytes (hw : ws = ⟨0, 0, 8, v⟩ :: s1W) (h : env.vars 104 = BitVec.ofNat 64 i) (hi : i < 64) {j l t : Nat} (hj : j < 1) (hl : l < 3) (ht : t < 8) :
    memByte env ws 8 b' (24 * j + (8 * l + t)) = some (Sym.byteOf (if l = 0 then BitVec.ofNat 64 (((env.vars 101).toNat >>> (i + j)) &&& 1) else 0#64) t) := by
  have e0 := bit1_eval h hi
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  obtain rfl : j = 0 := by omega
  rw [show i + 0 = i from rfl, ← e0]
  subst hw
  rcases hl' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- **What such a leaf writes** is the entry's stack or the side's blocks. -/
theorem limB_src (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) (h0 : A.rs[0]? = some (17, fsz + 72)) {m i : Nat} (him : i + m ≤ selLen a s b)
    (h8 : 0 < m → (A.envAt k g st.data).regions[8]? = some (off (g 100) (24 * i), 24 * m)) (hnw : 0 < selLen a s b → NoWrap (g 100) (24 * selLen a s b)) :
    ∀ p, InLim (A.envAt k g st.data) (limB m) p → scratchRet m0 S p ∨ (0 < m ∧ InRange (off (g 100) (24 * i)) (24 * m) p) := fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
  rcases List.mem_append.mp hq with hq | hq
  · exact .inl (limO_stack h hS (region0 h0 (base17 hA)) ⟨q, hq, b', sz, hb, h1, h2⟩)
  · rw [List.mem_singleton] at hq
    subst hq
    dsimp only at hb h1 h2
    have hm : 0 < m := by omega
    rw [h8 hm] at hb
    cases hb
    have := hnw (by omega)
    unfold NoWrap at this
    have e := toNat_off (a := g 100) (k := 24 * i) (by omega)
    exact .inr ⟨hm, (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩⟩

/-- **The next `m` bits written**: a leaf from a cut of the bits' loop with `i` bits done. -/
theorem bits_leaf (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) (h0 : A.rs[0]? = some (17, fsz + 72)) {m i : Nat} (him : i + m ≤ selLen a s b)
    (h8 : 0 < m → (A.envAt k g st.data).regions[8]? = some (off (g 100) (24 * i), 24 * m))
    {Q0 : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} (hP : PSide rt S σ0 m0 a o s (oW a s b) Q0 g st.data)
    (hQ0 : ∀ r cs L, Q0 r cs L g st.data → SelQ m0 a s b i (acc0 a s b) r cs L g st.data) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limB m) = true)
    (hby : (g 101).toNat = blkSel a s b → ∀ b' j l t, j < m → l < 3 → t < 8 → memByte (A.envAt k g st.data) Sy.mem 8 b' (24 * j + (8 * l + t)) =
      some (Sym.byteOf (if l = 0 then BitVec.ofNat 64 ((blkSel a s b >>> (i + j)) &&& 1) else 0#64) t))
    {g' : Nat → BitVec 64} (hg : ∀ j < 91, g' j = g j) (h93 : g' 93 = g 93) (h98 : g' 98 = g 98) (h99 : g' 99 = g 99) (h100 : g' 100 = g 100) (h101 : g' 101 = g 101) (h102 : g' 102 = g 102)
    {Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQ' : ∀ r cs L, Q0 r cs L g st.data → SelQ m0 a s b (i + m) (acc0 a s b) r cs L g' st'.data → Q' r cs L g' st'.data) : PSide rt S σ0 m0 a o s (oW a s b) Q' g' st'.data := by
  have hmem : 0 < selLen a s b → (g 100, 24 * selLen a s b) ∈ oW a s b g := fun hp => List.mem_append_right _ (by unfold selB; rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _)
  obtain ⟨-, -, -, σ1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hP
  have hnw : 0 < selLen a s b → NoWrap (g 100) (24 * selLen a s b) := fun hp => hB1.nw _ (List.mem_append_left _ (List.mem_append_left _ (hmem hp)))
  have hsrc := limB_src h hS hA h0 him h8 hnw
  have hin : ∀ p, 0 < m → InRange (off (g 100) (24 * i)) (24 * m) p → (g 100).toNat ≤ p.toNat ∧ p.toNat < (g 100).toNat + 24 * selLen a s b := fun p hm0 hr => by
    have := hnw (by omega)
    unfold NoWrap at this
    have e := toNat_off (a := g 100) (k := 24 * i) (by omega)
    rw [inRange_iff (by omega)] at hr
    omega
  have hso := hm.sameOutside_within hA.wf hw
  refine psideW_leaf h (by omega) hA hP hm hw (fun p hp => (hsrc p hp).imp_right fun ⟨hm0, hr⟩ => ⟨_, hmem (by omega), hin p hm0 hr⟩) (fun j hj => hg j (by omega))
    (oW_ghosts (hg 82 (by decide)) (hg 84 (by decide)) h100) fun σ r cs L hDS hB hLk hq => hQ' r cs L hq ?_
  have hq0 := hQ0 r cs L hq
  have hstk : ∀ q, InBlk (oW a s b g ++ L) q → ¬scratchRet m0 S q := fun q hq hs => stack_srcW h hs (blk_byte hB hq).1
  have hJL : ∀ q, InBlk (jobsW g ++ L) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hso q fun hl => by
    rcases hsrc q hl with hl | ⟨hm0, hl⟩
    · exact hstk q (InBlk.mono (fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx) hq) hl
    · have hB' : Blocks (widen a σ0) m0 σ st.data (selB a s b g ++ (jobsW g ++ L)) := hB.perm (by unfold oW; rw [← List.append_assoc]; exact List.Perm.append_right _ List.perm_append_comm)
      exact hB'.not_left hq ⟨(g 100, 24 * selLen a s b), by unfold selB; rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _, hin q hm0 hl⟩
  refine ⟨hq0.1.keep hs hg h93 h98 h99 h101 (fun x hx => hB.nw x ((List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx)) hJL,
    by rw [h102]; exact hq0.2.1, ?_⟩
  rw [h100]
  by_cases hm0 : m = 0
  · subst hm0
    have hsame : ∀ q, InBlk (oW a s b g ++ L) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hso q fun hl => (hsrc q hl).elim (hstk q hq) fun hc => absurd hc.1 (by omega)
    have := bits_keep (g' := g) (selBits_length _ _).le (fun x hx => hB.nw x hx) hsame rfl hq0.2.2
    exact this
  have hn := hnw (by omega)
  have hkey : ∀ j ≤ m, EsAt st'.data.dmem (g 100) ((selBits (blkSel a s b) (selLen a s b)).take (i + j)) := fun j => by
    induction j with
    | zero =>
      intro _
      refine ⟨hq0.2.2.1, fun t ht => (hso _ fun hl => ?_).trans (hq0.2.2.2 t ht)⟩
      rw [length_flatMap_toBytes, List.length_take, selBits_length] at ht
      have hn' := hn
      unfold NoWrap at hn'
      have ht' : t < 24 * i := by omega
      rcases hsrc _ hl with hl | ⟨-, hl⟩
      · exact hstk _ (inBlk_of (List.mem_append_left _ (hmem (by omega))) hn (by show t < 24 * _; omega)) hl
      · have e := toNat_off (a := g 100) (k := 24 * i) (by omega)
        have e' := toNat_add_ofNat (g 100) t (by omega)
        rw [inRange_iff (by omega), e, e'] at hl
        omega
    | succ j ih =>
      intro hj
      show EsAt _ _ (List.take (i + j + 1) _)
      refine bits_snoc (ih (by omega)) (by omega) hn fun l hl t ht => ?_
      have hr := hm.mem 8 _ _ (h8 (by omega)) (24 * j + (8 * l + t)) (by omega)
      rw [hby hq0.1.2.2.2.2.2 _ j l t (by omega) hl ht] at hr
      rw [show off (g 100) (24 * (i + j)) = off (off (g 100) (24 * i)) (24 * j) from (by rw [off, off, off, off_off]; congr 2; omega)]
      rw [off, off_off]
      exact hr
  exact hkey m le_rfl

/-- **What the bits' loop's conditions need**: `κ` and `μ` in their ghosts, `κ ≤ μ ≤ 64`, the buffer a block handed out since. -/
theorem sel_facts (h : BalanceInputs rt S σ0 a m0) {s b i : Nat} (hs : s < 3) {g : Nat → BitVec 64} {d : MachineData} {Q0 : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hP : PSide rt S σ0 m0 a o s (oW a s b) Q0 g d) (hQ0 : ∀ r cs L, Q0 r cs L g d → SelQ m0 a s b i (acc0 a s b) r cs L g d) : ∃ r cs L, Q0 r cs L g d ∧ SelQ m0 a s b i (acc0 a s b) r cs L g d ∧
      (blkOf a s b).kappa ≤ (sideLay a s).mu ∧ (sideLay a s).mu ≤ 64 ∧ (g 56).toNat = (sideLay a s).mu ∧ (g 93).toNat = (blkOf a s b).kappa ∧
      (0 < selLen a s b → ∃ σ1, NewBlk (widen a σ0) m0 σ1 d (g 100) (24 * selLen a s b)) := by
  obtain ⟨-, -, -, σ1, -, -, w, beta, zeta, -, -, -, hDS, -, -, cs, -, -, L, -, -, -, hB, -, -, -, hq⟩ := id hP
  have hq0 := hQ0 _ _ _ hq
  obtain ⟨hzl, hkl, hmu⟩ := hq0.1.1.zeta h.bounded hs
  exact ⟨_, _, _, hq, hq0, hkl, hmu, hDS.2.2.1.trans hzl, hq0.1.2.2.2.1, fun hp => ⟨σ1, (hB.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (by unfold selB; rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _))))).2.1⟩⟩

omit [Host] in
/-- The code's test of `μ < κ` fails. -/
theorem pan_false [Kraken.Labels] {env : Env} {mu kap : Nat} (h56 : (env.vars 56).toNat = mu) (h93 : (env.vars 93).toNat = kap) (hle : kap ≤ mu) : (SBool.cmp .ult .W64 (.var 56) (.var 93)).eval env = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, h56, h93]
  exact decide_eq_false (by omega)

/-- **`eq_eval` once all the bits are written**: a leaf of the bits' loop that writes the last `m` of them and makes the call. -/
theorem bits_eq (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) {s b : Nat} (hs : s < 3) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own))
    {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ (140, 16) :: ext) (hAlab : A.labels = c0.labels) (hd : DirtyOk A) (hborn : ∀ r ∈ A.born, 8 ≤ r) (h140 : g 140 = nibAt)
    {m i : Nat} (him : i + m = selLen a s b) (h8 : ∀ r b' n, 8 ≤ r → (A.regions g)[r]? = some (b', n) → 0 < m ∧ b' = off (g 100) (24 * i) ∧ n = 24 * m) (h8' : 0 < m → (A.regions g)[8]? = some (off (g 100) (24 * i), 24 * m))
    {Q0 : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} (hP : PSide rt S σ0 m0 a o s (oW a s b) Q0 g st.data)
    (hQ0 : ∀ r cs L, Q0 r cs L g st.data → SelQ m0 a s b i (acc0 a s b) r cs L g st.data) {cds : List (SBool × Bool)} {Sy : SState} {ws : List Write}
    (hok : leafOk A (.callTo (cbEq s ws)) ⟨[], Sy, .call eqEvalSym 5091⟩ = true) (hl : (⟨cds, Sy, .call eqEvalSym 5091⟩ : Leaf).Holds (A.envAt k g st.data) k st1) (hw : writesWithin Sy (limB m) = true)
    (hby : (g 101).toNat = blkSel a s b → ∀ b' j l t, j < m → l < 3 → t < 8 → memByte (A.envAt k g st.data) (⟨0, 0, 8, .retAddr⟩ :: ws) 8 b' (24 * j + (8 * l + t)) =
      some (Sym.byteOf (if l = 0 then BitVec.ofNat 64 ((blkSel a s b >>> (i + j)) &&& 1) else 0#64) t)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st1 := by
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hArs, c0_rs]; rfl
  have hm := hl.1
  have hsub : ∀ {σ : RtState} {d : MachineData}, 0 < m → NewBlk (widen a σ0) m0 σ d (g 100) (24 * selLen a s b) → NewBlk (widen a σ0) m0 σ d (off (g 100) (24 * i)) (24 * m) := fun hm0 hnb => hnb.sub (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, hnb⟩ := sel_facts h hs hP hQ0
  have hnw : 0 < selLen a s b → NoWrap (g 100) (24 * selLen a s b) := fun hp => (hnb hp).elim fun _ h => h.2.1
  have hP1 := bits_leaf (Q' := SelQ m0 a s b (selLen a s b) (acc0 a s b)) h hS hs hA h0 (by omega) h8' hP hQ0 hm hw (by rw [show Sy.mem = _ from leafOk_call_ws rfl hok]; exact hby) (g' := g) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl fun r cs L _ hq => by rw [him] at hq; exact hq
  refine eq_call h hS heq hs hA hArs hAlab hd hborn h140 (leafOk_callTo_conds.trans hok) hl rfl (fun p hp => hm.sameOutside_within hA.wf hw p fun hc => hp ?_) hP1 fun σ hrt L hB r b' n hr hb' => ?_
  · refine (limB_src h hS hA h0 (by omega) h8' hnw p hc).imp_right fun ⟨hm0, hr⟩ => ?_
    obtain ⟨σ1, hnb1⟩ := hnb (by omega)
    obtain ⟨t, ht, rfl⟩ := range_byte hr
    exact ((hsub hm0 hnb1).2.2 t ht).1
  · obtain ⟨hm0, rfl, rfl⟩ := h8 r b' n hr hb'
    exact fun t ht => new_ok h (hsub hm0 (hB.2 (g 100, 24 * selLen a s b) (List.mem_append_left _ (List.mem_append_right _ (by unfold selB; rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _)))).2.1) ht

omit [Host] in
/-- The regions of a cut of the blocks loop with one more. -/
theorem bCut_reg8 {s i j n ret : Nat} {blk : Sym} {regs : List (Reg64 × Sym)} {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {born : List Nat} {g : Nat → BitVec 64} :
    ((bCut s i blk [(j, n)] regs words ro al born ret).regions g)[8]? = some (g j, n) ∧ ∀ r b' n', 8 ≤ r → ((bCut s i blk [(j, n)] regs words ro al born ret).regions g)[r]? = some (b', n') → b' = g j ∧ n' = n := by
  have hreg : ∀ r, ((bCut s i blk [(j, n)] regs words ro al born ret).regions g)[r]? = ((c0.rs ++ [(140, 16), (j, n)])[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) := fun r => Cut.regions_get _ _ _
  refine ⟨by rw [hreg, c0_rs]; rfl, fun r b' n' hr hb => ?_⟩
  rw [hreg, c0_rs] at hb
  have hr9 : r < 9 := Classical.byContradiction fun hc => by
    rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  obtain rfl : r = 8 := by omega
  cases hb
  exact ⟨rfl, rfl⟩

/-- Its base. -/
theorem bCut_base8 {s i j n ret : Nat} {blk : Sym} {regs : List (Reg64 × Sym)} {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {born : List Nat} {g : Nat → BitVec 64} {d : MachineData} :
    ((bCut s i blk [(j, n)] regs words ro al born ret).envAt k g d).base 8 = g j := Env.base_eq (bCut_reg8 (s := s) (i := i) (ret := ret) (blk := blk) (regs := regs) (words := words) (ro := ro) (al := al) (born := born)).1

/-- **`cSo s`'s walk**: the last bit, then `eq_eval`. -/
theorem cSo_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSo s) (PSo rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := by
  obtain ⟨_, _, _, ⟨-, h104, hi, h103⟩, hq0, hkl, hmu, h56, h93, -⟩ := sel_facts h hs hA.p fun _ _ _ hq => hq.1
  have hN64 : selLen a s b ≤ 64 := by unfold selLen; omega
  have hpan := pan_false (env := (cSo s).envAt k g st.data) h56 h93 hkl
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsK (cSo s).i (cSo s).S = some
      [⟨[(.cmp .ult .W64 (.var 56) (.var 93), true)], S0, .at 5395⟩, ⟨[(.cmp .ult .W64 (.var 56) (.var 93), false)], S1, .call eqEvalSym 5091⟩] →
      cS1Chk s S0 S1 = true → Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := fun {S0 S1} hw hc => by
    simp only [cS1Chk, Bool.and_eq_true] at hc
    obtain ⟨-, c1⟩ := hc
    have hws := leafOk_call_ws (c := cbEq s s1W) rfl c1
    have hwi : writesWithin S1 (limB 1) = true := by unfold writesWithin; rw [show S1.mem = _ from hws]; decide
    refine At2.walk hp hA hw ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc', _⟩ => absurd (hpan.symm.trans hc'.1) (by decide), fun st1 hl => ?_, trivial⟩
    exact bits_eq h hS heq hs hA (ext := [(103, 24)]) rfl rfl bCut_dirty (by simp [cSo, bCut]) (bCut_nib hA) hi
      (fun r b' n hr hb => by obtain ⟨rfl, rfl⟩ := bCut_reg8.2 r b' n hr hb; exact ⟨by decide, h103, rfl⟩) (fun _ => by rw [← h103]; exact bCut_reg8.1) hA.p (fun _ _ _ hq => hq.1) c1 hl hwi
      fun h101 b' j l t hj hl ht => by
        rw [← h101]
        exact s1W_bytes rfl (show g 104 = _ by rw [← h104, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) hj hl ht
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cS10 w_cS10_ok
  · exact go w_cS11 w_cS11_ok
  · exact go w_cS12 w_cS12_ok

/-- **To the bits `i`, `i + 1`** (`cP2 s`): a leaf's edge there, its ghosts under `σ`. -/
theorem p2_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) {s b i : Nat} {Sy : SState}
    {σ : List (Nat × Sym)} {wo : Option (List Write)} (hok : leafOk A (.edge (cP2 s) 8 (some σ) wo) ⟨[], Sy, .at 5052⟩ = true) (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 5052))
    (hlow : ∀ r < 23, gOf σ (A.envAt k g st.data) r = g r) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt) (h103 : gOf σ (A.envAt k g st.data) 103 = off (g 100) (24 * i)) (h109 : gOf σ (A.envAt k g st.data) 109 = off (g 100) (24 * i + 32))
    (hi : i + 2 ≤ selLen a s b) {σ1 : RtState} (hnb : NewBlk (widen a σ0) m0 σ1 st.data (g 100) (24 * selLen a s b)) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cP2 s) P' (gOf σ (A.envAt k g st.data)) st' (rtRel (widen a σ0).own) := by
  obtain ⟨he, hcov⟩ := edge_cov hA hok (d' := st'.data)
  refine bq_nextW h hS hA hArs hAlab hm hpc he hlow h140 (fun q hq => ?_) (by rw [h103]; exact hnb.sub (by omega) (by decide)) (by decide) hcov hP
  rw [List.mem_singleton] at hq
  subst hq
  refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 32) bCut_base8.symm)
  show gOf σ (A.envAt k g st.data) 109 = gOf σ (A.envAt k g st.data) 103 + BitVec.ofInt 64 32
  rw [h103, h109, off, off, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide, off_off]

/-- **To a last bit `i`** (`cSo s`). -/
theorem so_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) {s b i : Nat} {Sy : SState}
    {σ : List (Nat × Sym)} {wo : Option (List Write)} (hok : leafOk A (.edge (cSo s) 8 (some σ) wo) ⟨[], Sy, .at 5071⟩ = true) (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 5071))
    (hlow : ∀ r < 23, gOf σ (A.envAt k g st.data) r = g r) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt) (h100 : gOf σ (A.envAt k g st.data) 100 = g 100) (h104 : (gOf σ (A.envAt k g st.data) 104).toNat = i)
    (h103 : gOf σ (A.envAt k g st.data) 103 = off (g 100) (24 * i))
    (hi : i + 1 = selLen a s b) {σ1 : RtState} (hnb : NewBlk (widen a σ0) m0 σ1 st.data (g 100) (24 * selLen a s b)) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSo s) P' (gOf σ (A.envAt k g st.data)) st' (rtRel (widen a σ0).own) := by
  obtain ⟨he, hcov⟩ := edge_cov hA hok (d' := st'.data)
  refine bq_nextW h hS hA hArs hAlab hm hpc he hlow h140 (fun q hq => ?_) (by rw [h103]; exact hnb.sub (by omega) (by decide)) (by decide) hcov hP
  rw [List.mem_singleton] at hq
  subst hq
  refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) bCut_base8.symm)
  show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 100) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 104)
    (BinOp.apply .mul .W64 (gOf σ (A.envAt k g st.data) 104) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = gOf σ (A.envAt k g st.data) 103 + BitVec.ofInt 64 0
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [off24 h104, h100, h103]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- The code's test of the bits' count's parity. -/
theorem par_eval [Kraken.Labels] {env : Env} {n : Nat} (h : (selN.eval env).toNat = n) (hn : n ≤ 64) : (SBool.cmp .eq .W8 (.bin .and .W8 selN (.lit 1)) (.lit 0)).eval env = decide (n % 2 = 0) := by
  have e : selN.eval env = BitVec.ofNat 64 n := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have key : ∀ n : Fin 65, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n.val) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n.val % 2 = 0) := by decide +kernel
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (selN.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [e]
  exact key ⟨n, by omega⟩

/-- **`cP2 s`'s walk**: two bits a pass, to `eq_eval`'s result. -/
theorem cP2_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) {s b : Nat} (hs : s < 3) :
    ∀ (e i : Nat), selLen a s b - i ≤ e → ∀ {g : Nat → BitVec 64} {st : MachineState}, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cP2 s) (PP2 rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own) →
      Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := by
  intro e
  induction e with
  | zero =>
    intro i he g st hA
    obtain ⟨_, _, _, ⟨-, -, -, hi, -⟩, -⟩ := sel_facts h hs hA.p fun _ _ _ hq => hq.1
    omega
  | succ e ih =>
  intro i he g st hA
  obtain ⟨_, _, _, ⟨-, h104, h2, hi, h134, h109, h103⟩, hq0, hkl, hmu, h56, h93, hnb⟩ := sel_facts h hs hA.p fun _ _ _ hq => hq.1
  obtain ⟨σ1, hnb⟩ := hnb (by omega)
  have hN64 : selLen a s b ≤ 64 := by unfold selLen; omega
  have hN := selN_eval (env := (cP2 s).envAt k g st.data) (g := g) rfl h56 h93 hkl
  have hpan := pan_false (env := (cP2 s).envAt k g st.data) h56 h93 hkl
  have h104' : g 104 = BitVec.ofNat 64 i := by rw [← h104, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlast : (SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).eval ((cP2 s).envAt k g st.data) = decide (2 * (selLen a s b / 2) = i + 2) := by
    show CmpOp.apply .eq .W64 (g 134) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104)) = _
    rw [eq_apply, h134]
    have : (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104)).toNat = i + 2 := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, h104]; omega
    rw [this]
  have hpar := par_eval (env := (cP2 s).envAt k g st.data) hN hN64
  have hby : ∀ {ws : List Write} {v : Sym}, ws = p2W ∨ ws = ⟨0, 0, 8, v⟩ :: p2W → (g 101).toNat = blkSel a s b → ∀ b' j l t, j < 2 → l < 3 → t < 8 → memByte ((cP2 s).envAt k g st.data) ws 8 b' (24 * j + (8 * l + t)) =
      some (Sym.byteOf (if l = 0 then BitVec.ofNat 64 ((blkSel a s b >>> (i + j)) &&& 1) else 0#64) t) := fun hws h101 b' j l t hj hl ht => by
    rw [← h101]
    exact p2W_bytes hws h104' (by omega) h2 hj hl ht
  have hr8 : 0 < 2 → ((cP2 s).regions g)[8]? = some (off (g 100) (24 * i), 24 * 2) := fun _ => by rw [← h103]; exact bCut_reg8.1
  have go : ∀ {S0 S1 S2 S3 : SState}, run code jumpTargets cutsK (cP2 s).i (cP2 s).S = some
      [⟨[((SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).not, true)], S0, .at 5052⟩,
        ⟨[(.cmp .ult .W64 (.var 56) (.var 93), true), (.cmp .eq .W8 (.bin .and .W8 selN (.lit 1)) (.lit 0), true), ((SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).not, false)], S1, .at 5395⟩,
        ⟨[(.cmp .ult .W64 (.var 56) (.var 93), false), (.cmp .eq .W8 (.bin .and .W8 selN (.lit 1)) (.lit 0), true), ((SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).not, false)], S2, .call eqEvalSym 5091⟩,
        ⟨[(.cmp .eq .W8 (.bin .and .W8 selN (.lit 1)) (.lit 0), false), ((SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).not, false)], S3, .at 5071⟩] →
      cP2Chk s S0 S1 S2 S3 = true → Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := fun {S0 S1 S2 S3} hw hc => by
    simp only [cP2Chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨c0, -⟩, c2⟩, c3⟩ := hc
    have hwi : ∀ {Sy : SState} {ws : List Write}, Sy.mem = ws → ws = p2W ∨ ws = ⟨0, 0, 8, .retAddr⟩ :: p2W → writesWithin Sy (limB 2) = true := fun he hws => by
      unfold writesWithin; rw [he]; rcases hws with rfl | rfl <;> decide
    have hlt : ∀ {v : Bool}, (SBool.cmp .eq .W64 (.var 134) (.bin .add .W64 (.lit 2) (.var 104))).not.eval ((cP2 s).envAt k g st.data) = v → (!decide (2 * (selLen a s b / 2) = i + 2)) = v := fun he => by
      rw [← he]; show _ = !(SBool.eval _ _); rw [hlast]
    refine At2.walk hp hA hw ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨_, hc', _⟩ => absurd (hpan.symm.trans hc'.1) (by decide), fun st1 hl => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
    · have hne : ¬2 * (selLen a s b / 2) = i + 2 := by simpa using hlt hc'.1
      have gne : ∀ j, j ≠ 103 → j ≠ 104 → j ≠ 109 → gOf σP ((cP2 s).envAt k g st.data) j = g j := fun j h3 h4 h9 => gOf_ne (by simp [σP, h3, h4, h9])
      have e104 : gOf σP ((cP2 s).envAt k g st.data) 104 = BitVec.ofNat 64 2 + g 104 := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      have e109 : gOf σP ((cP2 s).envAt k g st.data) 109 = off (g 100) (24 * (i + 2) + 32) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 109) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h109, BitVec.add_comm, off, off_off, show 24 * i + 32 + 48 = 24 * (i + 2) + 32 by omega, off]
      have e103 : gOf σP ((cP2 s).envAt k g st.data) 103 = off (g 100) (24 * (i + 2)) := by
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 109)) (BitVec.ofNat 64 32) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h109, BitVec.add_comm, off, off_off, show 24 * i + 32 + 48 = 24 * (i + 2) + 32 by omega, ← off_off, BitVec.add_sub_cancel]
      refine ih (i + 2) (by omega) (p2_edge h hS hA (ext := [(140, 16), (103, 48)]) rfl rfl c0 hm hpc (fun r hr => gne r (by omega) (by omega) (by omega)) ((gne 140 (by decide) (by decide) (by decide)).trans (bCut_nib hA)) e103 e109 (by omega) hnb ?_)
      refine bits_leaf h hS hs hA rfl (m := 2) hi hr8 hA.p (fun _ _ _ hq => hq.1) hm (hwi (leafOk_edge_ws c0) (.inl rfl)) (by rw [show S0.mem = _ from leafOk_edge_ws c0]; exact hby (v := .retAddr) (.inl rfl))
        (fun j hj => gne j (by omega) (by omega) (by omega)) (gne 93 (by decide) (by decide) (by decide)) (gne 98 (by decide) (by decide) (by decide)) (gne 99 (by decide) (by decide) (by decide))
        (gne 100 (by decide) (by decide) (by decide)) (gne 101 (by decide) (by decide) (by decide)) (gne 102 (by decide) (by decide) (by decide)) fun _ _ _ hq hq' => ⟨hq', ?_, by omega, by omega, ?_, ?_, ?_⟩
      · rw [e104, BitVec.toNat_add, BitVec.toNat_ofNat, h104]; omega
      · rw [gne 134 (by decide) (by decide) (by decide)]; exact h134
      · rw [e109, gne 100 (by decide) (by decide) (by decide)]
      · rw [e103, gne 100 (by decide) (by decide) (by decide)]
    · have h1 : 2 * (selLen a s b / 2) = i + 2 := by simpa using hlt hl.2.1.2.2.1
      have h0 : selLen a s b % 2 = 0 := of_decide_eq_true (hpar.symm.trans hl.2.1.2.1)
      exact bits_eq h hS heq hs hA (ext := [(103, 48)]) rfl rfl bCut_dirty (by simp [cP2, bCut]) (bCut_nib hA) (m := 2) (by omega)
        (fun r b' n hr hb => by obtain ⟨rfl, rfl⟩ := bCut_reg8.2 r b' n hr hb; exact ⟨by decide, h103, rfl⟩) hr8 hA.p (fun _ _ _ hq => hq.1) c2 hl (hwi (leafOk_call_ws (c := cbEq s p2W) rfl c2) (.inr rfl)) (hby (.inr rfl))
    · have h1 : 2 * (selLen a s b / 2) = i + 2 := by simpa using hlt hc'.2.1
      have h0 : ¬selLen a s b % 2 = 0 := of_decide_eq_false (hpar.symm.trans hc'.1)
      have gne : ∀ j, j ≠ 103 → j ≠ 104 → gOf σS ((cP2 s).envAt k g st.data) j = g j := fun j h3 h4 => gOf_ne (by simp [σS, h3, h4])
      have e104 : gOf σS ((cP2 s).envAt k g st.data) 104 = BitVec.ofNat 64 2 + g 104 := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      have n104 : (gOf σS ((cP2 s).envAt k g st.data) 104).toNat = i + 2 := by rw [e104, BitVec.toNat_add, BitVec.toNat_ofNat, h104]; omega
      have e103 : gOf σS ((cP2 s).envAt k g st.data) 103 = off (g 100) (24 * (i + 2)) := by
        rw [← off24 n104, e104]
        show BinOp.apply .add .W64 (g 100) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104))
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 104)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      refine cSo_walk (i := i + 2) hp h hS heq hs (so_edge h hS hA (b := b) (ext := [(140, 16), (103, 48)]) rfl rfl c3 hm hpc (fun r hr => gne r (by omega) (by omega)) ((gne 140 (by decide) (by decide)).trans (bCut_nib hA)) (gne 100 (by decide) (by decide)) n104 e103 (by omega) hnb ?_)
      refine bits_leaf h hS hs hA rfl (m := 2) hi hr8 hA.p (fun _ _ _ hq => hq.1) hm (hwi (leafOk_edge_ws c3) (.inl rfl)) (by rw [show S3.mem = _ from leafOk_edge_ws c3]; exact hby (v := .retAddr) (.inl rfl))
        (fun j hj => gne j (by omega) (by omega)) (gne 93 (by decide) (by decide)) (gne 98 (by decide) (by decide)) (gne 99 (by decide) (by decide))
        (gne 100 (by decide) (by decide)) (gne 101 (by decide) (by decide)) (gne 102 (by decide) (by decide)) fun _ _ _ hq hq' => ⟨hq', n104, by omega, ?_⟩
      rw [e103, gne 100 (by decide) (by decide)]
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cP20 w_cP20_ok
  · exact go w_cP21 w_cP21_ok
  · exact go w_cP22 w_cP22_ok

/-- **`cSel s`'s walk**: from the buffer with no bits to `eq_eval`'s result. -/
theorem cSel_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := by
  obtain ⟨_, _, _, -, hq0, hkl, hmu, h56, h93, hnb⟩ := sel_facts h hs hA.p fun _ _ _ hq => hq
  have hN64 : selLen a s b ≤ 64 := by unfold selLen; omega
  have hN := selN_eval (env := (cSel s).envAt k g st.data) (g := g) rfl h56 h93 hkl
  have hpan := pan_false (env := (cSel s).envAt k g st.data) h56 h93 hkl
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 selN selN) (.lit 0)).eval ((cSel s).envAt k g st.data) = decide (selLen a s b = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (selN.eval _) (selN.eval _)) (BitVec.ofNat 64 0) = _
    rw [eq_apply]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [hN]; rfl
  have hone : (SBool.cmp .eq .W64 (.var 56) (.bin .add .W64 (.var 93) (.lit 1))).eval ((cSel s).envAt k g st.data) = decide (selLen a s b = 1) := by
    show CmpOp.apply .eq .W64 (g 56) (BinOp.apply .add .W64 (g 93) (BitVec.ofNat 64 1)) = _
    have : (BinOp.apply .add .W64 (g 93) (BitVec.ofNat 64 1)).toNat = (blkOf a s b).kappa + 1 := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, h93]; omega
    rw [eq_apply, h56, this]
    unfold selLen
    exact decide_eq_decide.mpr (by omega)
  have h8 : ∀ {r b' n}, 8 ≤ r → ((cSel s).regions g)[r]? = some (b', n) → False := fun {r b' n} hr hb => by
    have hl : ((cSel s).regions g).length = 8 := by
      show ((cSel s).rs.map _).length = 8
      rw [List.length_map]
      show ((cD s).rs ++ [(140, 16)]).length = 8
      rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; rfl
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  have go : ∀ {S0 S1 S2 S3 : SState}, run code jumpTargets cutsK (cSel s).i (cSel s).S = some
      [⟨[(.cmp .ult .W64 (.var 56) (.var 93), true), (.cmp .eq .W64 (.bin .and .W64 selN selN) (.lit 0), true)], S0, .at 5395⟩,
        ⟨[(.cmp .ult .W64 (.var 56) (.var 93), false), (.cmp .eq .W64 (.bin .and .W64 selN selN) (.lit 0), true)], S1, .call eqEvalSym 5091⟩,
        ⟨[((SBool.cmp .eq .W64 (.var 56) (.bin .add .W64 (.var 93) (.lit 1))).not, true), (.cmp .eq .W64 (.bin .and .W64 selN selN) (.lit 0), false)], S2, .at 5052⟩,
        ⟨[((SBool.cmp .eq .W64 (.var 56) (.bin .add .W64 (.var 93) (.lit 1))).not, false), (.cmp .eq .W64 (.bin .and .W64 selN selN) (.lit 0), false)], S3, .at 5071⟩] →
      cSelChk s S0 S1 S2 S3 = true → Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st := fun {S0 S1 S2 S3} hw hc => by
    simp only [cSelChk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨-, c1⟩, c2⟩, c3⟩ := hc
    have hlt : ∀ {v : Bool}, (SBool.cmp .eq .W64 (.var 56) (.bin .add .W64 (.var 93) (.lit 1))).not.eval ((cSel s).envAt k g st.data) = v → (!decide (selLen a s b = 1)) = v := fun he => by
      rw [← he]; show _ = !(SBool.eval _ _); rw [hone]
    refine At2.walk hp hA hw ⟨trivial, rfl, trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc', _⟩ => absurd (hpan.symm.trans hc'.1) (by decide), fun st1 hl => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
    · have h0 : selLen a s b = 0 := of_decide_eq_true (hz.symm.trans hl.2.1.2.1)
      exact bits_eq h hS heq hs hA (ext := []) rfl rfl bCut_dirty (by simp [cSel, bCut]) (bCut_nib hA) (m := 0) (i := 0) (by omega)
        (fun r b' n hr hb => (h8 hr hb).elim) (fun hm => absurd hm (by decide)) hA.p (fun _ _ _ hq => hq) c1 hl (by unfold writesWithin; rw [show S1.mem = _ from leafOk_call_ws (c := cbEq s []) rfl c1]; decide) fun _ _ _ _ _ hj => absurd hj (by omega)
    · have h0 : ¬selLen a s b = 0 := of_decide_eq_false (hz.symm.trans hc'.2.1)
      have h1 : ¬selLen a s b = 1 := by simpa using hlt hc'.1
      obtain ⟨σ1, hnb⟩ := hnb (by omega)
      have gne : ∀ j, j ≠ 103 → j ≠ 104 → j ≠ 109 → j ≠ 134 → gOf σP0 ((cSel s).envAt k g st.data) j = g j := fun j h3 h4 h9 h13 => gOf_ne (by simp [σP0, h3, h4, h9, h13])
      have e104 : gOf σP0 ((cSel s).envAt k g st.data) 104 = BitVec.ofNat 64 0 := rfl
      have e109 : gOf σP0 ((cSel s).envAt k g st.data) 109 = off (g 100) (24 * 0 + 32) := by
        show BinOp.apply .add .W64 (g 100) (BitVec.ofNat 64 32) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      have e103 : gOf σP0 ((cSel s).envAt k g st.data) 103 = off (g 100) (24 * 0) := by
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 100) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.add_sub_cancel]; exact (BitVec.add_zero _).symm
      have e134 : (gOf σP0 ((cSel s).envAt k g st.data) 134).toNat = 2 * (selLen a s b / 2) := by
        have key : ∀ n : Fin 65, (BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423486) (BitVec.ofNat 64 n.val)).toNat = 2 * (n.val / 2) := by decide +kernel
        show (BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423486) (selN.eval _)).toNat = _
        rw [show selN.eval ((cSel s).envAt k g st.data) = BitVec.ofNat 64 (selLen a s b) from by rw [show selLen a s b = _ from hN.symm, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
        exact key ⟨_, by omega⟩
      refine cP2_walk hp h hS heq hs _ 0 le_rfl (p2_edge h hS hA (b := b) (ext := [(140, 16)]) rfl rfl c2 hm hpc (fun r hr => gne r (by omega) (by omega) (by omega) (by omega)) ((gne 140 (by decide) (by decide) (by decide) (by decide)).trans (bCut_nib hA)) e103 e109 (by omega) hnb ?_)
      refine bits_leaf h hS hs hA rfl (m := 0) (i := 0) (by omega) (fun hm => absurd hm (by decide)) hA.p (fun _ _ _ hq => hq) hm (by unfold writesWithin; rw [show S2.mem = _ from leafOk_edge_ws c2]; decide) (fun _ _ _ _ _ hj => absurd hj (by omega))
        (fun j hj => gne j (by omega) (by omega) (by omega) (by omega)) (gne 93 (by decide) (by decide) (by decide) (by decide)) (gne 98 (by decide) (by decide) (by decide) (by decide)) (gne 99 (by decide) (by decide) (by decide) (by decide))
        (gne 100 (by decide) (by decide) (by decide) (by decide)) (gne 101 (by decide) (by decide) (by decide) (by decide)) (gne 102 (by decide) (by decide) (by decide) (by decide)) fun _ _ _ hq hq' => ⟨hq', by rw [e104]; rfl, by omega, by omega, e134, ?_, ?_⟩
      · rw [e109, gne 100 (by decide) (by decide) (by decide) (by decide)]
      · rw [e103, gne 100 (by decide) (by decide) (by decide) (by decide)]
    · have h1 : selLen a s b = 1 := by simpa using hlt hc'.1
      obtain ⟨σ1, hnb⟩ := hnb (by omega)
      have gne : ∀ j, j ≠ 103 → j ≠ 104 → gOf σS0 ((cSel s).envAt k g st.data) j = g j := fun j h3 h4 => gOf_ne (by simp [σS0, h3, h4])
      have n104 : (gOf σS0 ((cSel s).envAt k g st.data) 104).toNat = 0 := rfl
      have e103 : gOf σS0 ((cSel s).envAt k g st.data) 103 = off (g 100) (24 * 0) := by
        show BinOp.apply .add .W64 (g 100) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        simp only [BinOp.apply, low_W64, ext_W64]; rfl
      refine cSo_walk (i := 0) hp h hS heq hs (so_edge h hS hA (b := b) (i := 0) (ext := [(140, 16)]) rfl rfl c3 hm hpc (fun r hr => gne r (by omega) (by omega)) ((gne 140 (by decide) (by decide)).trans (bCut_nib hA)) (gne 100 (by decide) (by decide)) n104 e103 (by omega) hnb ?_)
      refine bits_leaf h hS hs hA rfl (m := 0) (i := 0) (by omega) (fun hm => absurd hm (by decide)) hA.p (fun _ _ _ hq => hq) hm (by unfold writesWithin; rw [show S3.mem = _ from leafOk_edge_ws c3]; decide) (fun _ _ _ _ _ hj => absurd hj (by omega))
        (fun j hj => gne j (by omega) (by omega)) (gne 93 (by decide) (by decide)) (gne 98 (by decide) (by decide)) (gne 99 (by decide) (by decide))
        (gne 100 (by decide) (by decide)) (gne 101 (by decide) (by decide)) (gne 102 (by decide) (by decide)) fun _ _ _ hq hq' => ⟨hq', n104, by omega, ?_⟩
      rw [e103, gne 100 (by decide) (by decide)]
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cSel0 w_cSel0_ok
  · exact go w_cSel1 w_cSel1_ok
  · exact go w_cSel2 w_cSel2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
