module

public import ProverAsm.Bus.X64.Balance.Decompose.OFormK
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `decompose_prove`'s owned blocks: the block's constant

`cFo_leaf`: each of `cFo s`'s leaves adds `eq_hi · β` to the form's constant, which takes the facts with the forms of the first `b` blocks to those with the block's constant (`accO a s b 0`). `bits_free`: `free`
of the selector's bits' buffer, to `cFr s`, with the forms of the first `b + 1` blocks.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Bus.X64.Balance.CutState (vb)

@[expose] public section

/-- **A form with another constant**: its first 48 bytes and its buffers as they were. -/
theorem FormIn.cst {d d' : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {f : BusForm} {v : E} (hnp : NoWrap p 72) (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hag : ∀ q, InBlk L q → d'.get? q = d.get? q)
    (h48 : ∀ i < 48, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hv : BytesAt d' (off p 48) v.toBytes) (h : FormIn d L p f) : FormIn d' L p { f with constant := v } := by
  unfold NoWrap at hnp
  have hag' : ∀ q, InBlk [(p, 48)] q → d'.get? q = d.get? q := fun q ⟨x, hx, h1, h2⟩ => by
    rw [List.mem_singleton] at hx
    subst hx
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact h48 i hi
  have hnw' : ∀ x ∈ [(p, 48)], NoWrap x.1 x.2 := fun x hx => by rw [List.mem_singleton] at hx; subst hx; unfold NoWrap; dsimp only; omega
  have hB : InBlks [(p, 48)] p 48 := .inr ⟨_, List.mem_singleton_self _, le_rfl, le_rfl⟩
  obtain ⟨⟨pc, ⟨hv1, he⟩, hpc⟩, ⟨pp, hvp, ⟨hnp', hps⟩, hpp⟩, -, hz⟩ := h
  refine ⟨⟨pc, ⟨vec_in hnw' hag' hB (o := 0) rfl (by omega) hv1, es_in hnw hag (by simpa using hpc) he⟩, hpc⟩,
    ⟨pp, vec_in hnw' hag' hB (o := 24) (toNat_off (by omega)) (by omega) hvp, ⟨hnp', fun i hi => ?_⟩, hpp⟩, hv, usize_in hnw' hag' hB (o := 0) rfl (by omega) hz⟩
  have hi' : i < f.prods.length := hi
  have hlt := inBlks_lt hnw hpp (by omega)
  obtain ⟨h1, h2, h3⟩ := hps i hi'
  exact ⟨usize_in hnw hag hpp (o := 40 * i) (toNat_off (by omega)) (by omega) h1,
    usize_in hnw hag hpp (o := 40 * i + 8) (toNat_off (by omega)) (by omega) h2,
    bytes_in hnw hag hpp (o := 40 * i + 16) (toNat_off (by omega)) (by rw [E_toBytes_length]; omega) h3⟩

/-- The bytes of the form's constant written. -/
theorem cstW_bytes [Kraken.Labels] {env : Env} {s : Nat} {ws : List Write} {w0 : Write} {b' : BitVec 64} (hw : ws = cstW s ∨ (ws = w0 :: cstW s ∧ w0.r = 0)) {l t : Nat} (hl : l < 3) (ht : t < 8) :
    memByte env ws 9 b' (48 + (8 * l + t)) = some (Sym.byteOf ((cstE s l).eval env) t) := by
  have key : memByte env (cstW s) 9 b' (48 + (8 * l + t)) = some (Sym.byteOf ((cstE s l).eval env) t) := by
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases hl' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases hw with rfl | ⟨rfl, h0⟩
  · exact key
  · rw [← key, memByte, memByte, findWrite, ite_eq_right (by rw [h0]; omega)]

/-- What a leaf of `cFo s` writes: the frame and the form's constant. -/
def limF : List (Nat × Nat × Nat) := limO ++ [(9, 48, 72)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- The product's factors at `cFo s`. -/
theorem cst_limbs {s b : Nat} (hs : s < 3) {r : List E × E × List E} {g : Nat → BitVec 64} {d : MachineData} {c : Cut2} (hhi : HiQ a s b r g)
    (hb : (sideBeta r.2.1 s).toBytes = wordsBytes [g (61 + 7 * s), g (62 + 7 * s), g (63 + 7 * s)]) :
    LimbsOk (c.envAt k g d) (.var 105) (.var 106) (.var 107) (xorS (.var 106) (.var 105)) (xorS (.var 107) (.var 106)) (xorS (.var 107) (.var 105)) (sv s 61) (sv s 62) (sv s 63) (eqHi a r s b) (sideBeta r.2.1 s) := by
  have e0 : g 105 = lw (eqHi a r s b) 0 := hhi 0 (by decide)
  have e1 : g 106 = lw (eqHi a r s b) 1 := hhi 1 (by decide)
  have e2 : g 107 = lw (eqHi a r s b) 2 := hhi 2 (by decide)
  have b0 := lw_words hb (l := 0) (by decide)
  have b1 := lw_words hb (l := 1) (by decide)
  have b2 := lw_words hb (l := 2) (by decide)
  have hx : ∀ i j, (xorS (.var i) (.var j)).eval (c.envAt k g d) = g i ^^^ g j := fun i j => by
    show BinOp.apply .xor .W64 (g i) (g j) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have hsv : ∀ j, (sv s j).eval (c.envAt k g d) = g (j + 7 * s) := fun j => by
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    all_goals rfl
  exact ⟨e0, e1, e2, by rw [hx, e1, e0]; rfl, by rw [hx, e2, e1]; rfl, by rw [hx, e2, e0]; rfl, (hsv 61).trans b0.symm, (hsv 62).trans b1.symm, (hsv 63).trans b2.symm⟩

/-- **The block's constant added**: `cFo s`'s leaves. -/
theorem cFo_leaf (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFo s) (PFo rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) {Sy : SState} (hm : Match ((cFo s).envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limF = true)
    (hby : ∀ b' l t, l < 3 → t < 8 → memByte ((cFo s).envAt k g st.data) Sy.mem 9 b' (48 + (8 * l + t)) = some (Sym.byteOf ((cstE s l).eval ((cFo s).envAt k g st.data)) t))
    {g' : Nat → BitVec 64} (hg : ∀ j < 91, g' j = g j) (h100 : g' 100 = g 100) {Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQ' : ∀ r cs L L', OwQ m0 a s b (acc0 a s b) r cs L g st.data → (g 102).toNat = selLen a s b → HiQ a s b r g → g 108 = off (g (78 + s)) (72 * ownT a s b) → BlkFacts m0 a s b (accO a s b 0) r cs L' g' st'.data → Q' r cs L' g' st'.data) :
    PSideG rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW (oW a s b) noObs Q' g' st'.data := by
  obtain ⟨hdf, hin, hag, σ, hPI⟩ := hA.p
  have ht : ownT a s b < 6 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨⟨⟨-, hown, -⟩, -⟩, -⟩, -⟩⟩ := id hPI
    exact own_lt h.bounded hs hown
  obtain ⟨r, cs, L, c, pr, f, ⟨⟨⟨hq, h102⟩, hhi⟩, h108⟩, hDS, hrt, hB, -, hXL, hpw, hf, hc, hpr, hform, hgo⟩ := form_open h hs ht hPI hin hag fun _ _ _ hq => hq.1.1.1.1
  have hXB : ∀ x ∈ formX (g (78 + s)) c pr, x ∈ oW a s b g ++ claimsW g ++ L := fun x hx => List.mem_append_right _ (hXL x hx)
  have hbw := hB.nw _ (hXB _ List.mem_cons_self)
  unfold NoWrap at hbw
  dsimp only at hbw
  have hp : (off (g (78 + s)) (72 * ownT a s b)).toNat = (g (78 + s)).toNat + 72 * ownT a s b := toNat_off (by omega)
  have h9 : ((cFo s).envAt k g st.data).regions[9]? = some (g 108, 72) := by
    show ((cFo s).regions g)[9]? = _
    rw [Cut.regions_get]; rfl
  have hso := hm.sameOutside_within hA.wf hw
  -- what the leaf writes
  have hsrc : ∀ p, InLim ((cFo s).envAt k g st.data) limF p → scratchRet m0 S p ∨ ((g 108).toNat + 48 ≤ p.toNat ∧ p.toNat < (g 108).toNat + 72) := fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl (limO_stack h hS (region0 (c := cFo s) rfl (base17 hA)) ⟨q, hq, b', sz, hb, h1, h2⟩)
    · rw [List.mem_singleton] at hq
      subst hq
      rw [h9] at hb
      cases hb
      exact .inr ⟨h1, h2⟩
  have hbuf : ∀ p, (g 108).toNat + 48 ≤ p.toNat ∧ p.toNat < (g 108).toNat + 72 → InBlk [(g (78 + s), 432)] p := fun p hp' => ⟨_, List.mem_singleton_self _, by rw [h108, hp] at hp'; dsimp only; omega, by rw [h108, hp] at hp'; dsimp only; omega⟩
  have hbX : ∀ p, InBlk [(g (78 + s), 432)] p → InBlk (formX (g (78 + s)) c pr) p := fun p hp => InBlk.mono (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self) hp
  have hsame : ∀ q, InBlk (oW a s b g ++ claimsW g ++ L) q → ¬((g 108).toNat + 48 ≤ q.toNat ∧ q.toNat < (g 108).toNat + 72) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hn => hso q fun hl =>
    (hsrc q hl).elim (fun hs => stack_srcW h hs (blk_byte hB hq).1) hn
  have hk := hm.kept_ro hA.wf
  have hrt' : RtAt rt (widen a σ0) m0 σ st'.data := hrt.frame hso hk (fun q hq ho => (hsrc q hq).elim (fun hs => stack_srcW h hs (hrt.2.2 q ho)) fun hb => (blk_byte hB (InBlk.mono hXB (hbX q (hbuf q hb)))).2.1 ho)
    fun l hl i hi hq => (hsrc _ hq).elim (fun hs => (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl i hi hs) fun hb => got_srcW h hl hi (blk_byte hB (InBlk.mono hXB (hbX _ (hbuf _ hb)))).1
  have hmv : Moves rt S m0 σ σ (InBlk (formX (g (78 + s)) c pr)) st.data st'.data := .of_leaf hrt' hk fun q hq => hso q fun hl => hq ((hsrc q hl).imp_right fun hb => hbX q (hbuf q hb))
  -- the constant
  have hconst : BytesAt st'.data.dmem (off (off (g (78 + s)) (72 * ownT a s b)) 48) (f.constant + eqHi a r s b * sideBeta r.2.1 s).toBytes := by
    refine bytes_of_lw (by unfold NoWrap; rw [toNat_off (by omega)]; omega) fun l hl t ht => ?_
    have hb9 : ((cFo s).envAt k g st.data).base 9 = off (g (78 + s)) (72 * ownT a s b) := (Env.base_eq h9).trans h108
    have hl9 : (Sym.load 9 (48 + 8 * l) 8).eval ((cFo s).envAt k g st.data) = lw f.constant l := by
      have hu := lw_of_bytes (by unfold NoWrap; rw [toNat_off (by omega)]; omega) hform.2.2.1 hl
      rw [off_off'] at hu
      exact (load8 hb9 hu).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have hr := hm.mem 9 _ _ h9 (48 + (8 * l + t)) (by omega)
    have he : (cstE s l).eval ((cFo s).envAt k g st.data) = lw (f.constant + eqHi a r s b * sideBeta r.2.1 s) l :=
      eval_limbEk (tab7_ok h hS hA) (cst_limbs hs hhi (hDS.2.2.2.2.2.2.2.2.1 s hs).2.2.2.2.2.1) hl hl9
    rw [hby _ l t hl ht, he, h108] at hr
    rw [off, off_off]
    exact hr
  have hbufe : ∀ i < 432, ¬(72 * ownT a s b + 48 ≤ i ∧ i < 72 * ownT a s b + 72) → st'.data.dmem.get? (g (78 + s) + BitVec.ofNat 64 i) = st.data.dmem.get? (g (78 + s) + BitVec.ofNat 64 i) := fun i hi hn => by
    have e : (g (78 + s) + BitVec.ofNat 64 i).toNat = (g (78 + s)).toNat + i := toNat_off (a := g (78 + s)) (k := i) (by omega)
    exact hsame _ ⟨_, hXB _ List.mem_cons_self, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩ (by rw [h108, hp, e]; omega)
  have h48 : ∀ i < 48, st'.data.dmem.get? (off (g (78 + s)) (72 * ownT a s b) + BitVec.ofNat 64 i) = st.data.dmem.get? (off (g (78 + s)) (72 * ownT a s b) + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, off_off]; exact hbufe _ (by omega) (by omega)
  have hhdr : ∀ {o' : Nat} {x : BitVec 64 × Nat}, o' + 16 ≤ 48 → HdrAt st.data.dmem (off (g (78 + s)) (72 * ownT a s b + o')) x → HdrAt st'.data.dmem (off (g (78 + s)) (72 * ownT a s b + o')) x := fun {o' x} ho hx => by
    rw [← off_off'] at hx ⊢
    refine HdrAt.keep (L := [(off (g (78 + s)) (72 * ownT a s b), 48)]) (fun y hy => by rw [List.mem_singleton] at hy; subst hy; unfold NoWrap; dsimp only; omega) (fun q ⟨y, hy, h1, h2⟩ => ?_) (.inr ⟨_, List.mem_singleton_self _, le_rfl, le_rfl⟩) ho hx
    rw [List.mem_singleton] at hy
    subst hy
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact h48 i hi
  have hX2 : ∀ x ∈ vb 24 c ++ vb 40 pr, x ∈ formX (g (78 + s)) c pr := fun x hx => List.mem_cons_of_mem _ hx
  have hnoX : ∀ q, InBlk (vb 24 c ++ vb 40 pr) q → ¬((g 108).toNat + 48 ≤ q.toNat ∧ q.toNat < (g 108).toNat + 72) := fun q hq hb => by
    obtain ⟨y, hy, h1, h2⟩ := hq
    obtain ⟨z, hz, h3, h4⟩ := hbuf q hb
    rw [List.mem_singleton] at hz
    subst hz
    have hap := (List.pairwise_cons.mp hpw).1 y hy
    unfold Apart at hap
    dsimp only at hap h3 h4
    omega
  refine hgo σ st'.data pr (blkForm a r s b 0) g' (accO a s b 0) Q' hmv (leaf_hole hm hA.wf rfl) (hm.df.trans hdf) (fun x hx _ => hx) (fun x hx => (hB.2 x (hXB x ?_)).2.2) (fun x hx => .inl hx)
    (fun x hx => ⟨?_, fun y _ hy he => hy (he ▸ hx)⟩) (fun i hi hn => hbufe i hi (by omega)) (hhdr (o' := 0) (by decide) hc) (hhdr (o' := 24) (by decide) hpr) ?_ hg h100 rfl fun L' hbf => hQ' r cs L L' hq h102 hhi h108 hbf
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact hX2 x (List.mem_append_left _ hx)
  · have hxX := hX2 x (List.mem_append_right _ hx)
    have hb := hB.2 x (hXB x hxX)
    exact ⟨hb.1, hb.2.2, fun i hi => .inr (.inr (inBlk_of hxX hb.2.1.2.1 hi))⟩
  · exact FormIn.cst (by unfold NoWrap; omega) (fun x hx => hB.nw x (hXB x (hX2 x hx))) (fun q hq => hsame q (InBlk.mono (fun x hx => hXB x (hX2 x hx)) hq) (hnoX q hq)) h48 hconst hform

end

end

end ProverAsm.Bus.X64.Balance.Decompose
