module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndEq
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TailDef
import ProverAsm.Heavy

/-!
# `chi_weights` in `prove_layer` (x86-64)

- `els_put`: a walk that writes one entry of a list of elements;
- `ChAt.turn`: a position, the three entries that it adds to; `ChAt.loop`: all positions (9592 to 9728).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Layer (along_lt)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb limbN)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- What the loop over the positions keeps, but the batch weights and its registers. -/
structure ChK (c : LCall) (P : Ptrs3) (rw' T Q Eb : BitVec 64) (s y b : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (m : MachineData) : Prop where
  hd : Hd c P rw' T Q s np nr cs K d0 m
  kw : Kw c P Q Eb s y np nr m
  n64 : FW c.m0 m 64 2048
  bk : BK c b m
  eq : ElemsAt m.dmem Eb 2048 fun x ↦ (eqTable cs).getD x 0

/-- The loop's vector registers. -/
structure ChV (y b : E) (m : MachineData) : Prop where
  v13 : L2 m .mm13 (toF y).c0 (toF y).c1
  vb : L2 m .mm14 (toF b).c0 (toF b).c1 ∧ L2 m .mm15 (toF b).c2 ((toF b).c0 ^^^ (toF b).c1)
  vq : Kar3 m .mm0 .mm1 .mm2 (b * b)

end

public section

section
variable [Kraken.Labels] {c : LCall} {P : Ptrs3} {rw' T Q Eb : BitVec 64} {s y b : E} {np nr : Nat} {cs : List E} {K K' : List Region} {d0 : DataMem} {m m' : MachineData} {W : List (Nat × Nat)}

theorem ChK.eff (H : ChK c P rw' T Q Eb s y b np nr cs K d0 m) (E1 : Eff c K' W m.dmem m'.dmem)
    (hW : (offR twR W && offR kwR W && offR [(64, 72), (160, 176), (352, 368), (384, 400)] W) = true) (hb : ∀ b ∈ (Eb, 49152) :: bE T Q K, b ∈ K') : ChK c P rw' T Q Eb s y b np nr cs K d0 m' := by
  simp only [Bool.and_eq_true] at hW
  have h := E1.fr hW.2
  exact ⟨H.hd.eff E1 hW.1.1 (hb _ (by simp)) fun b h ↦ hb b (by simp [h]), H.kw.eff E1 hW.1.2, fwSame h (by decide) H.n64, KarAt.congr h (by decide) H.bk, els_eff H.eq E1 (sz := 49152) (hb _ (by simp)) (by decide)⟩

/-- A register's own two words. -/
theorem ownV_get {S : SState} {r : RegMm} (h : ownV S r = true) {env : Env} (hm : Match env S m') (hz : ∀ j < 2, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j) {x z : BitVec 64} (H : L2 m r x z) : L2 m' r x z := by
  unfold ownV at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, p0, e0⟩ := laneIs_get h.1 (by decide) hm
  obtain ⟨_, p1, e1⟩ := laneIs_get h.2 (by decide) hm
  rw [of_decide_eq_true p0, hz 0 (by decide)] at e0
  rw [of_decide_eq_true p1, hz 1 (by decide)] at e1
  exact ⟨e0.trans H.1, e1.trans H.2⟩

theorem ChV.next {S : SState} (h : chR.all (ownV S) = true) {env : Env} (hm : Match env S m') (hz : ∀ r, ∀ j < 2, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j) (H : ChV y b m) : ChV y b m' := by
  have h := fun r hr ↦ List.all_eq_true.mp h r hr
  exact ⟨ownV_get (h _ (by simp [chR])) hm (hz _) H.v13, ⟨ownV_get (h _ (by simp [chR])) hm (hz _) H.vb.1, ownV_get (h _ (by simp [chR])) hm (hz _) H.vb.2⟩,
    ⟨ownV_get (h _ (by simp [chR])) hm (hz _) H.vq.lo, ownV_get (h _ (by simp [chR])) hm (hz _) H.vq.mid, ownV_get (h _ (by simp [chR])) hm (hz _) H.vq.cross⟩⟩

/-- **The element that a leaf has at the start of a region.** -/
theorem elIs_get {S : SState} {r : Nat} {at_ : List (Sym × List Nat)} {its : List It} (h : elIs S r at_ its = true) {env : Env} {el : Nat → ProverAsm.FieldE.F192} (ha : AtOk env el at_) (hm : Match env S m') {p : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (p, n)) (hn : 24 ≤ n) {z : E} (hz : valE el its = toF z) : ∀ t < 3, WordAt m'.dmem (p + BitVec.ofNat 64 (8 * t)) 8 (limb (toF z) t).toNat := fun t ht ↦ by
  have h := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  split at h
  · rename_i v _ _
    rw [Bool.and_eq_true] at h
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hr (by omega) (wroteAt_get h.1))
    rwa [isLimb_sound ha ht h.2, hz] at this
  · cases h

/-- The indices that the code makes from `j`. -/
theorem idx_get {env : Env} {j : Nat} (hj : j < 1600) (h : env.regs .rdi = BitVec.ofNat 64 j) : ca9.eval env = BitVec.ofNat 64 (j % 64) ∧ ca10.eval env = BitVec.ofNat 64 (j / 64 % 5) ∧ ca11.eval env = BitVec.ofNat 64 (5 * (j / 320)) ∧
    ca12.eval env = BitVec.ofNat 64 (keccakAlong j 1) ∧ cacx.eval env = BitVec.ofNat 64 (laneA j 1) := by
  have hi := List.all_eq_true.mp idx_ok j (List.mem_range.mpr hj)
  simp only [idxOk, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩ := hi
  have key : ∀ {s : Sym} {x : BitVec 64}, cev (diOf j) (fun _ ↦ none) s = some x → s.eval env = x := fun {s x} hs ↦ cev_sound (fun r z hz ↦ by
    unfold diOf at hz
    split at hz
    · rename_i e; cases hz; rw [e, h]
    · cases hz) (fun _ _ hx ↦ by cases hx) s hs
  exact ⟨key h1, key h2, key h3, key h4, key h5⟩

theorem idx_get2 {env : Env} {j : Nat} (hj : j < 1600) (h9 : env.regs .r9 = BitVec.ofNat 64 (j % 64)) (h10 : env.regs .r10 = BitVec.ofNat 64 (j / 64 % 5)) (h11 : env.regs .r11 = BitVec.ofNat 64 (5 * (j / 320))) :
    cb10.eval env = BitVec.ofNat 64 (keccakAlong j 2) ∧ cbcx.eval env = BitVec.ofNat 64 (laneA j 2) := by
  have hi := List.all_eq_true.mp idx_ok j (List.mem_range.mpr hj)
  simp only [idxOk, Bool.and_eq_true, decide_eq_true_eq] at hi
  have key : ∀ {s : Sym} {x : BitVec 64}, cev (xyOf j) (fun _ ↦ none) s = some x → s.eval env = x := fun {s x} hs ↦ cev_sound (fun r z hz ↦ by
    unfold xyOf at hz
    split at hz
    · rename_i e; cases hz; rw [e, h9]
    split at hz
    · rename_i e; cases hz; rw [e, h10]
    split at hz
    · rename_i e; cases hz; rw [e, h11]
    · cases hz) (fun _ _ hx ↦ by cases hx) s hs
  exact ⟨key hi.1.2, key hi.2⟩

end

theorem laneA_lt (j : Nat) {i : Nat} (hj : j < 1600) : laneA j i < 25 := by unfold laneA; omega

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st st' s0 : MachineState} {M : MachineState → Prop}

/-- **A walk that writes one entry** of a list of elements. -/
theorem els_put {env : Env} {T : To} (W : Went k c lines bl sp pf pv σ env T st st') {b : Region} {n r i : Nat} {f : Nat → E} {z : E} (h : ElemsAt st.data.dmem b.1 n f) (hp : T.hp = [(r, [(0, 24)])])
    (hr : env.regions[r]? = some (b.1 + BitVec.ofNat 64 (24 * i), 24)) (hN : NoWrap b.1 b.2) (hb : 24 * n ≤ b.2) (hi : i < n) (hk : ∀ q, InRange b.1 b.2 q → Keep c σ st.data.dmem q)
    (hw : ∀ t < 3, WordAt st'.data.dmem (b.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * t)) 8 (limb (toF z) t).toNat) : ElemsAt st'.data.dmem b.1 n (upd f i z) := fun j hj ↦ by
  by_cases hij : j = i
  · subst hij
    rw [upd_at]
    have h0 := hw 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
    exact elem_words.mpr ⟨h0, hw 1 (by decide), hw 2 (by decide)⟩
  rw [upd_ne f z hij]
  refine Rows.ElemAt.congr (h j hj) fun t ht ↦ W.byte (hk _ ?_) fun x hx b' n' hb' j' hj' e ↦ ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  rw [hp, List.mem_singleton] at hx
  subst hx
  rw [hr] at hb'
  cases hb'
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
  have e1 := congrArg BitVec.toNat e
  unfold NoWrap at hN
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e1
  omega

end

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q Eb C : BitVec 64} {s y b : LeanVM.Parameters.E} {np nr : Nat} {cs : List LeanVM.Parameters.E} {K : List Region} {d0 : DataMem} {st s0 : MachineState} {M : MachineState → Prop}
  {sp : Sponge} {pf : List UInt8} {j : Nat}

omit [Host] in
theorem toF_xor (x z : LeanVM.Parameters.E) (t : Nat) : limb (toF (x + z)) t = limb (toF x) t ^^^ limb (toF z) t := by
  show limb ((toF x).add (toF z)) t = _
  exact ProverX64V3Clmul.KeccakGkr.RowsSums.limb_add _ _ _

theorem ChAt.turn (hp : Placed code k) (he : LEntry c) (H : ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf 9592 j st) (hj : j < 1600)
    (cont : ∀ b' st', ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf (if b' then 9728 else 9592) (j + 1) st' → b' = decide (j + 1 = 1600) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have hCm : (C, 38400) ∈ bC C Eb T Q K := List.mem_cons_self ..
  have hEm : (Eb, 49152) ∈ bC C Eb T Q K := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hCne : ∀ {b : Region}, b ∈ (Eb, 49152) :: bE T Q K → (C, 38400) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  have hN : NoWrap C 38400 := KeptB.ok he A.run (b := (C, 38400)) (.inl hCm)
  have k0 : ChK c P rw' T Q Eb s y b np nr cs K d0 st.data := ⟨H.hd, H.kw, H.n64, H.bk, H.eq⟩
  have v0 : ChV y b st.data := ⟨H.v13, H.vb, H.vq⟩
  have a1 := along_lt hj 1
  have a2 := along_lt hj 2
  set e := (eqTable cs).getD j 0 with he'
  have hee : ElemAt st.data.dmem (Eb + BitVec.ofNat 64 (24 * j)) e := H.eq j (by omega)
  have hBb : ∀ b' ∈ (Eb, 49152) :: bE T Q K, ∀ i n, KeptB c (bC C Eb T Q K) b' ∧ ∀ x ∈ [(⟨(C, 38400), i, n⟩ : Ob)], x.b ≠ b' := fun b' hb i n ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx; exact hCne hb⟩
  have hO : ∀ {i : Nat}, i < 1600 → ∀ q, InRange (C + BitVec.ofNat 64 (24 * i)) 24 q → Ours c (bC C Eb T Q K) q := fun {i} hi q hq ↦ ours_of_w (b := (C, 38400)) (.inl hCm) (sub_in (by show 24 * i + 24 ≤ 38400; omega) hq)
  have sx : ∀ {env : Env} {r : Reg64} {n : Nat}, env.regs r = BitVec.ofNat 64 n → (s8 (s3 (.reg r))).eval env = BitVec.ofNat 64 (24 * n) := fun {env r n} h ↦ ev_s83 (x := .reg r) h
  -- The entry `j`.
  have cev1 := idx_get (env := oE st.data c [] [⟨(C, 38400), 24 * j, 24⟩] [⟨(Eb, 49152), 24 * j, 24⟩] (k + 0)) hj H.rdi
  refine walkO hp he A 0 (fx := []) [⟨(C, 38400), 24 * j, 24⟩] [⟨(Eb, 49152), 24 * j, 24⟩] (nw := 1) caRun1 (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hCm, (show 0 < 24 by decide), by show 24 * j + 24 ≤ 38400; omega⟩)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hEm, (show 0 < 24 by decide), by show 24 * j + 24 ≤ 49152; omega⟩) (List.pairwise_singleton _ _)
    (fun x hx z hz ↦ by obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hz; exact hCne (List.mem_cons_self ..)) trivial ⟨?_, ?_, trivial⟩ trivial trivial trivial fun F hF s1 W1 b1 E1 ↦ ?_
  · refine (ToRound.ev_add _ _).trans ?_
    show reg st.data .rbx + reg st.data .rax = (C + BitVec.ofNat 64 (24 * j)) + 16#64
    rw [H.rbx, H.rax, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc]
  · refine (ToRound.ev_add _ _).trans ((congrArg (· + _) (oE_fl H.kw.eb)).trans ?_)
    show Eb + reg st.data .rax = (Eb + BitVec.ofNat 64 (24 * j)) + 16#64
    rw [H.rax, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  rotate_left
  · have := W1.conds (.cmp .eq .W64 (fL 64) (.reg .rdi), true) (by simp [toCaP])
    rw [ev_eq, show (Sym.reg .rdi).eval _ = reg st.data .rdi from rfl, H.rdi, fe' H.n64, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at this
    exact absurd this (by change ¬ 2048 = j; omega)
  · have := W1.conds (.not (.cmp .ult .W64 cacx (.lit 25)), true) (by simp [toCaP])
    have h25 := laneA_lt (i := 1) j hj
    rw [show (SBool.not (.cmp .ult .W64 cacx (.lit 25))).eval _ = !(SBool.cmp .ult .W64 cacx (.lit 25)).eval _ from rfl, ev_ult, cev1.2.2.2.2, ev_lit,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_true (show laneA j 1 < 25 % 2 ^ 64 from h25)] at this
    cases this
  have A1 := W1.at he A (fun q ⟨z, hz, b', n, hb', hq⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hz
    cases hb'
    exact hO hj q hq) (.inl rfl) rfl
  have E1 := E1 _ fun b hb ↦ hBb b hb _ _
  have k1 := k0.eff E1 (by decide) fun _ h ↦ h
  obtain ⟨S1, hm1, hmo1⟩ := W1.raw
  simp only [toCa1, Bool.and_eq_true] at hmo1
  obtain ⟨⟨hv1, l0⟩, l1⟩ := hmo1
  have v1 := v0.next hv1 hm1 fun _ _ _ ↦ rfl
  have el2 : ∀ t < 3, (Sym.load 2 (8 * t) 8).eval (oE st.data c [] [⟨(C, 38400), 24 * j, 24⟩] [⟨(Eb, 49152), 24 * j, 24⟩] (k + 0)) = limb (toF e) t := fun t ht ↦
    ld_eval (i := 2) (b := (Eb + BitVec.ofNat 64 (24 * j), 24)) rfl (elem_limb hee ht)
  have el1 : ∀ t < 3, (Sym.load 1 (8 * t) 8).eval (oE st.data c [] [⟨(C, 38400), 24 * j, 24⟩] [⟨(Eb, 49152), 24 * j, 24⟩] (k + 0)) = limb (toF (chF (eqTable cs) b j j)) t := fun t ht ↦
    ld_eval (i := 1) (b := (C + BitVec.ofNat 64 (24 * j), 24)) rfl (elem_limb (H.w j hj) ht)
  have w1 : ElemsAt s1.data.dmem C 1600 (upd (chF (eqTable cs) b j) j (chF (eqTable cs) b j j + e)) := els_put W1 (b := (C, 38400)) (r := 1) H.w rfl rfl hN (show 24 * 1600 ≤ 38400 by decide) hj (fun q hq ↦ A.run.blk_keep he hCm hq) fun t ht ↦ by
    have hb2 : (oE st.data c [] [⟨(C, 38400), 24 * j, 24⟩] [⟨(Eb, 49152), 24 * j, 24⟩] (k + 0)).base 1 = C + BitVec.ofNat 64 (24 * j) := rfl
    rw [toF_xor]
    interval_cases t
    · have := W1.words (1, 0, xw (.load 2 0 8) (.load 1 0 8)) (by simp [toCa1])
      rw [hb2, ToRound.ev_xor, el2 0 (by decide), el1 0 (by decide), BitVec.xor_comm] at this
      exact this
    · have := W1.words (1, 8, xw (.load 2 8 8) (.load 1 8 8)) (by simp [toCa1])
      rw [hb2, ToRound.ev_xor, el2 1 (by decide), el1 1 (by decide), BitVec.xor_comm] at this
      exact this
    · have := W1.words (1, 16, xw (.load 1 16 8) (.load 2 16 8)) (by simp [toCa1])
      rw [hb2, ToRound.ev_xor, el2 2 (by decide), el1 2 (by decide)] at this
      exact this
  have m3 : L2 s1.data .mm3 (toF e).c0 (toF e).c1 := by
    obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm1
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm1
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0.trans (el2 0 (by decide)), e1.trans (el2 1 (by decide))⟩
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toCa1.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have hz14 : reg s1.data .r14 = (toF e).c2 := (g1 (v := .load 2 16 8) (by simp [toCa1])).trans (el2 2 (by decide))
  have h12 := (g1 (r := .r12) (v := ca12) (by simp [toCa1])).trans cev1.2.2.2.1
  have rbx1 := (g1 (r := .rbx) (v := .reg .rbx) (by simp [toCa1, ProveLayer.same])).trans H.rbx
  have rax1 := (g1 (r := .rax) (v := .reg .rax) (by simp [toCa1, ProveLayer.same])).trans H.rax
  have rdi1 := (g1 (r := .rdi) (v := .reg .rdi) (by simp [toCa1, ProveLayer.same])).trans H.rdi
  have r131 := (g1 (r := .r13) (v := .reg .r13) (by simp [toCa1, ProveLayer.same])).trans H.r13
  generalize hy1 : chF (eqTable cs) b j j + e = y1 at w1
  generalize hf1 : upd (chF (eqTable cs) b j) j y1 = f1 at w1
  -- The entry `along j 1`.
  have cev2 := idx_get2 (env := oE s1.data c [.red] [⟨(C, 38400), 24 * keccakAlong j 1, 24⟩] [] (k + 0)) hj ((g1 (r := .r9) (v := ca9) (by simp [toCa1])).trans cev1.1) ((g1 (r := .r10) (v := ca10) (by simp [toCa1])).trans cev1.2.1)
    ((g1 (r := .r11) (v := ca11) (by simp [toCa1])).trans cev1.2.2.1)
  refine walkO hp he A1 0 (fx := [.red]) [⟨(C, 38400), 24 * keccakAlong j 1, 24⟩] [] (nw := 1) cbRun1 (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hCm, (show 0 < 24 by decide), by show 24 * keccakAlong j 1 + 24 ≤ 38400; omega⟩) (fun _ h ↦ absurd h List.not_mem_nil) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    trivial ⟨ToRound.al_ok (b := C + BitVec.ofNat 64 (24 * keccakAlong j 1)) (n := 24) rfl (by rw [ToRound.ev_add, sx h12]; exact congrArg (· + _) rbx1), trivial⟩ trivial trivial trivial fun F hF s2 W2 b2 E2 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  swap
  · have := W2.conds (.and (.not (.cmp .ult .W64 cbcx (.lit 24))) (.not (.cmp .eq .W64 cbcx (.lit 24))), true) (by simp [toCbP])
    have h25 := laneA_lt (i := 2) j hj
    have e1 : (SBool.and (.not (.cmp .ult .W64 cbcx (.lit 24))) (.not (.cmp .eq .W64 cbcx (.lit 24)))).eval (oE s1.data c [.red] [⟨(C, 38400), 24 * keccakAlong j 1, 24⟩] [] (k + 0)) =
      (!(SBool.cmp .ult .W64 cbcx (.lit 24)).eval _ && !(SBool.cmp .eq .W64 cbcx (.lit 24)).eval _) := rfl
    rw [e1, ev_ult, ev_eq, cev2.2, ev_lit, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne] at this
    have h24 : laneA j 2 = 24 := by
      have : ¬ laneA j 2 < 24 := this.1
      omega
    exact absurd (by rw [h24]) this.2
  have A2 := W2.at he A1 (fun q ⟨z, hz, b', n, hb', hq⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hz
    cases hb'
    exact hO a1 q hq) (.inl rfl) rfl
  have E2 := E2 _ fun b hb ↦ hBb b hb _ _
  have k2 := k1.eff E2 (by decide) fun _ h ↦ h
  obtain ⟨S2, hm2, hmo2⟩ := W2.raw
  simp only [toCb1, Bool.and_eq_true] at hmo2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv2, hel2⟩, o3⟩, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hmo2
  have v2 := v1.next hv2 hm2 fun _ _ _ ↦ rfl
  have n1 : ∀ (x z w : LeanVM.Parameters.E) i, RowsSums.xorN (limbN (el3 x z w)) [i] = limbN (el3 x z w) i := fun x z w ↦ xorN_one _
  have n2 : ∀ (x z w : LeanVM.Parameters.E) i i', RowsSums.xorN (limbN (el3 x z w)) [i, i'] = limbN (el3 x z w) i ^^^ limbN (el3 x z w) i' := fun x z w ↦ xorN_two _
  have atB2 : AtOk (oE s1.data c [.red] [⟨(C, 38400), 24 * keccakAlong j 1, 24⟩] [] (k + 0)) (el3 b e (f1 (keccakAlong j 1))) atB := by
    obtain ⟨-, -, -, -, q4, q5⟩ := k1.bk
    rw [lf8] at q5
    refine AtOk.append ?_ (regL_at (x := 2) (i := 2) (b := (C + BitVec.ofNat 64 (24 * keccakAlong j 1), 24)) rfl rfl (w1 _ a1))
    exact .cons (v1.vb.1.1.trans (n1 _ _ _ 0).symm) (.cons (v1.vb.1.2.trans (n1 _ _ _ 1).symm) (.cons (v1.vb.2.1.trans (n1 _ _ _ 2).symm) (.cons (v1.vb.2.2.trans (n2 _ _ _ 0 1).symm) (.cons ((oE_fl q4).trans (n2 _ _ _ 0 2).symm)
      (.cons ((oE_fl q5).trans (n2 _ _ _ 1 2).symm) (.cons (m3.1.trans (n1 _ _ _ 3).symm) (.cons (m3.2.trans (n1 _ _ _ 4).symm) (.cons (hz14.trans (n1 _ _ _ 5).symm) .nil))))))))
  have w2 := els_put W2 (b := (C, 38400)) (r := 2) w1 rfl rfl hN (show 24 * 1600 ≤ 38400 by decide) a1 (fun q hq ↦ A1.run.blk_keep he hCm hq) (elIs_get hel2 atB2 hm2 (r := 2) (p := C + BitVec.ofNat 64 (24 * keccakAlong j 1)) (n := 24) rfl (by decide) (val3 b e (f1 (keccakAlong j 1))))
  have g2 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toCb1.regs → reg s2.data r = v.eval _ := fun h ↦ W2.regs _ h
  have m32 := ownV_get o3 hm2 (fun _ _ ↦ rfl) m3
  have h10 := (g2 (r := .r10) (v := cb10) (by simp [toCb1])).trans cev2.1
  have rbx2 := (g2 (r := .rbx) (v := .reg .rbx) (by simp [toCb1, ProveLayer.same])).trans rbx1
  have rax2 := (g2 (r := .rax) (v := .reg .rax) (by simp [toCb1, ProveLayer.same])).trans rax1
  have rdi2 := (g2 (r := .rdi) (v := .reg .rdi) (by simp [toCb1, ProveLayer.same])).trans rdi1
  have r132 := (g2 (r := .r13) (v := .reg .r13) (by simp [toCb1, ProveLayer.same])).trans r131
  have ln : ∀ {r : RegMm} {i : Nat} {v : Sym}, laneIs S2 r i (· = v) = true → i < 8 → lane64 (s2.data.zmms.get512 r) i = v.eval (oE s1.data c [.red] [⟨(C, 38400), 24 * keccakAlong j 1, 24⟩] [] (k + 0)) := fun h hi ↦ by
    obtain ⟨_, p0, e0⟩ := laneIs_get h hi hm2
    rwa [of_decide_eq_true p0] at e0
  have t0 := (ln c0 (by decide)).trans hz14
  have t1 := (ln c1 (by decide)).trans ((ToRound.ev_xor _ _).trans ((congrArg₂ (· ^^^ ·) m3.2 m3.1).trans (BitVec.xor_comm _ _)))
  have t2 := (ln c2 (by decide)).trans ((ToRound.ev_xor _ _).trans ((congrArg₂ (· ^^^ ·) hz14 m3.1).trans (BitVec.xor_comm _ _)))
  have t3 := (ln c3 (by decide)).trans ((ToRound.ev_xor _ _).trans ((congrArg₂ (· ^^^ ·) hz14 m3.2).trans (BitVec.xor_comm _ _)))
  generalize hy2 : f1 (keccakAlong j 1) + b * e = y2 at w2
  generalize hf2 : upd f1 (keccakAlong j 1) y2 = f2 at w2
  -- The entry `along j 2`.
  refine walkO hp he A2 0 (fx := []) [⟨(C, 38400), 24 * keccakAlong j 2, 24⟩] [] (nw := 1) ccRun1 (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hCm, (show 0 < 24 by decide), by show 24 * keccakAlong j 2 + 24 ≤ 38400; omega⟩) (fun _ h ↦ absurd h List.not_mem_nil) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    trivial ⟨ToRound.al_ok (b := C + BitVec.ofNat 64 (24 * keccakAlong j 2)) (n := 24) rfl (by rw [ToRound.ev_add, sx h10]; exact congrArg (· + _) rbx2), trivial⟩ ⟨vecOk_lit (fun _ _ ↦ rfl) ⟨ln c4 (by decide), ln c5 (by decide)⟩, trivial⟩
    trivial trivial fun F hF s3 W3 b3 E3 ↦ ?_
  have hb : ∃ b', F = toCc b' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    exact hF.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩
  obtain ⟨b', rfl⟩ := hb
  have E3 := E3 _ fun b hb ↦ hBb b hb _ _
  have k3 := k2.eff E3 (by cases b' <;> decide) fun _ h ↦ h
  obtain ⟨S3, hm3, hmo3⟩ := W3.raw
  simp only [toCc, Bool.and_eq_true] at hmo3
  obtain ⟨hv3, hel3⟩ := hmo3
  have v3 := v2.next hv3 hm3 fun _ _ _ ↦ rfl
  have atC3 : AtOk (oE s2.data c [] [⟨(C, 38400), 24 * keccakAlong j 2, 24⟩] [] (k + 0)) (el3 (b * b) e (f2 (keccakAlong j 2))) atC := by
    refine AtOk.append ?_ (regL_at (x := 2) (i := 1) (b := (C + BitVec.ofNat 64 (24 * keccakAlong j 2), 24)) rfl rfl (w2 _ a2))
    exact .cons (v2.vq.lo.1.trans (n1 _ _ _ 0).symm) (.cons (v2.vq.lo.2.trans (n1 _ _ _ 1).symm) (.cons (v2.vq.mid.1.trans (n1 _ _ _ 2).symm) (.cons (v2.vq.mid.2.trans (n2 _ _ _ 0 1).symm) (.cons (v2.vq.cross.1.trans (n2 _ _ _ 0 2).symm)
      (.cons (v2.vq.cross.2.trans (n2 _ _ _ 1 2).symm) (.cons (m32.1.trans (n1 _ _ _ 3).symm) (.cons (m32.2.trans (n1 _ _ _ 4).symm) (.cons (t0.trans (n1 _ _ _ 5).symm) (.cons (t1.trans (n2 _ _ _ 3 4).symm) (.cons (t2.trans (n2 _ _ _ 3 5).symm)
      (.cons (t3.trans (n2 _ _ _ 4 5).symm) .nil)))))))))))
  have w3 := els_put W3 (b := (C, 38400)) (r := 1) w2 rfl rfl hN (show 24 * 1600 ≤ 38400 by decide) a2 (fun q hq ↦ A2.run.blk_keep he hCm hq) (elIs_get hel3 atC3 hm3 (r := 1) (p := C + BitVec.ofNat 64 (24 * keccakAlong j 2)) (n := 24) rfl (by decide) (val3 (b * b) e (f2 (keccakAlong j 2))))
  have g3 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toCc b').regs → reg s3.data r = v.eval _ := fun h ↦ W3.regs _ h
  have hdi : (sA (.reg .rdi) (.lit 1)).eval (oE s2.data c [] [⟨(C, 38400), 24 * keccakAlong j 2, 24⟩] [] (k + 0)) = BitVec.ofNat 64 (j + 1) := by
    rw [ev_add, show (Sym.reg .rdi).eval _ = reg s2.data .rdi from rfl, rdi2, ev_lit, ofNat_add64]
  have hcd := W3.conds (.not (.cmp .eq .W64 (sA (.reg .rdi) (.lit 1)) (.lit 1600)), !b') (by simp [toCc])
  have hbj : b' = decide (j + 1 = 1600) := by
    have h1 : (!(SBool.cmp .eq .W64 (sA (.reg .rdi) (.lit 1)) (.lit 1600)).eval (oE s2.data c [] [⟨(C, 38400), 24 * keccakAlong j 2, 24⟩] [] (k + 0))) = !b' := hcd
    rw [ev_eq, hdi, ev_lit] at h1
    have h2 := Bool.not_inj h1
    rw [← h2, Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  refine cont b' s3 ⟨⟨_, _, _, b3, W3.stop⟩, k3.hd, k3.kw, k3.n64, k3.bk, k3.eq, ?_, (g3 (v := .reg .rbx) (by simp [toCc, ProveLayer.same])).trans rbx2, (g3 (v := .reg .r13) (by simp [toCc, ProveLayer.same])).trans r132,
    (g3 (v := sA (.lit 24) (.reg .rax)) (by simp [toCc])).trans ?_, (g3 (v := sA (.reg .rdi) (.lit 1)) (by simp [toCc])).trans hdi, v3.v13, v3.vb, v3.vq⟩ hbj
  · rw [chF_succ _ _ hj]
    subst hf2 hy2 hf1 hy1
    exact w3
  · rw [ev_add, show (Sym.reg .rax).eval _ = reg s2.data .rax from rfl, rax2, ev_lit, ofNat_add64]
    congr 1
    omega

/-- **All positions** (9592 to 9728). -/
theorem ChAt.loop (hp : Placed code k) (he : LEntry c) (cont : ∀ st', ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf 9728 1600 st' → Goes k s0 M st') :
    ∀ {n j : Nat} {st : MachineState}, j + n = 1600 → 0 < n → ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf 9592 j st → Goes k s0 M st := by
  intro n
  induction n with
  | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro j st hjn _ H
    refine H.turn hp he (by omega) fun b' st' H' hb ↦ ?_
    cases b' with
    | true =>
      have e : j + 1 = 1600 := of_decide_eq_true hb.symm
      rw [e] at H'
      exact cont st' H'
    | false => exact ih (by omega) (by have := of_decide_eq_false hb.symm; omega) H'

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.ChAt.loop
