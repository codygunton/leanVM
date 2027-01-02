module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.LinRun
import ProverAsm.Heavy

/-!
# The result and the releases of `prove_layer` (x86-64)

From 9845 to 9927: the next claim is put in the result (`copy`), and the run's blocks are released one by one but the point's and the weights', which the result names (`first_free`, `FrAt.free`, `frees_all`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb limbN)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- **The next claim in the result's bytes**: the point's and the weights' headers, the value, the instances' weights. -/
structure Res (c : LCall) (P : Ptrs3) (w1 : BitVec 64) (s y : E) (np nr : Nat) (d : DataMem) : Prop where
  words : ∀ p ∈ [(0, np), (8, P.point.toNat), (16, nr), (24, 1600), (32, w1.toNat), (40, 1600)], WordAt d (c.out + BitVec.ofNat 64 p.1) 8 p.2
  val : ElemAt d (c.out + BitVec.ofNat 64 48) y
  mu : ElemsAt d (c.out + BitVec.ofNat 64 72) 16 fun i ↦ (keccakInstanceWeights s).getD i 0

/-- **After the copy of the instances' weights** (9853). -/
structure CpAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb C w1 : BitVec 64) (s y : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (f : Nat → E) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines ((w1, 38400) :: bC C Eb T Q K) sp pf pv σ 9853 st
  ln : LnK c P rw' T Q Eb s y np nr cs K d0 st.data
  rbx : reg st.data .rbx = C
  r14 : reg st.data .r14 = P.packW
  r12 : reg st.data .r12 = w1
  r15 : reg st.data .r15 = c.out
  out : ElemsAt st.data.dmem w1 1600 f
  val : ElemAt st.data.dmem (c.out + BitVec.ofNat 64 48) y
  mu : ElemsAt st.data.dmem (c.out + BitVec.ofNat 64 72) 16 fun i ↦ (keccakInstanceWeights s).getD i 0

/-- The frame's words that the releases read. -/
def twF (c : LCall) (P : Ptrs3) (rw' T Q Eb : BitVec 64) (s : E) (np nr : Nat) : List (Nat × Nat) := (32, Eb.toNat) :: (608, Q.toNat) :: (2432, 2048) :: twL c P rw' T Q s np nr

/-- **Before the release at `i`**, with the blocks `bs` to release. -/
structure FrAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb w1 : BitVec 64) (s y : E) (np nr : Nat) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (f : Nat → E) (i : Nat) (bs : List Region) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ bl, AtL k c lines bl sp pf pv σ i st ∧ ∀ b ∈ (w1, 38400) :: (P.point, 24 * np) :: bs, b ∈ bl
  tw : ∀ p ∈ twF c P rw' T Q Eb s np nr, FW c.m0 st.data p.1 p.2
  r14 : reg st.data .r14 = P.packW
  rbx : 9868 < i → reg st.data .rbx = (Kraken.label! "free").toBitVec
  res : Res c P w1 s y np nr st.data.dmem
  out : ElemsAt st.data.dmem w1 1600 f
  pt : Same (BlB [(P.point, 24 * np)]) d0 st.data.dmem

/-- The release `f` is of the block `b`: the frame holds its address (or R14 does), and the code's test of its capacity lets it. -/
def FreeOf (c : LCall) (P : Ptrs3) (rw' T Q Eb : BitVec 64) (s : E) (np nr : Nat) (f : Nat × Nat × Nat × Option (Nat × Nat)) (b : Region) : Prop :=
  (if f.2.2.1 = 0 then b.1 = P.packW else (f.2.2.1, b.1.toNat) ∈ twF c P rw' T Q Eb s np nr) ∧ ∀ q, f.2.2.2 = some q → q ∈ twF c P rw' T Q Eb s np nr

/-- Each release starts where the one before it returned, the last at 9927. -/
def links : Nat → List (Nat × Nat × Nat × Option (Nat × Nat)) → Bool
  | i, [] => decide (i = 9927)
  | i, f :: fs => decide (f.1 = i) && links f.2.1 fs

/-- The blocks in the order of their releases. -/
def relBl (P : Ptrs3) (rw' T Q Eb : BitVec 64) : List Region :=
  [(Eb, 49152), (Q, 264), (T, 96), (rw', 38400), (P.bound, 48), (P.eval, 442368), (P.split, 115200), (P.consts, 38400), (P.sums, 24), (P.polys, 38400), (P.basis, 147456), (P.toField, 147456), (P.packW, 768), (P.perPack, 36096), (P.rounds, 16)]

end

public section

section
variable [Kraken.Labels] {c : LCall} {P : Ptrs3} {rw' T Q Eb w1 : BitVec 64} {s y : E} {np nr : Nat} {cs : List E} {K K' : List Region} {d d' : DataMem} {W : List (Nat × Nat)}

omit [Kraken.Labels] in
theorem add3 (b : BitVec 64) (o u v : Nat) : b + BitVec.ofNat 64 o + BitVec.ofNat 64 u + BitVec.ofNat 64 v = b + BitVec.ofNat 64 (o + u + v) := by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

omit [Kraken.Labels] in
theorem Res.same (H : Res c P w1 s y np nr d) (hs : ∀ q, InRange c.out 456 q → d'.get? q = d.get? q) : Res c P w1 s y np nr d' where
  words p hp := (H.words p hp).of_agree fun i hi ↦ hs _ (by
    have : p.1 ≤ 40 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega))
  val := Rows.ElemAt.congr H.val fun i hi ↦ hs _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_of_lt _ (by omega))
  mu i hi := Rows.ElemAt.congr (H.mu i hi) fun t ht ↦ hs _ (by rw [add3]; exact inRange_of_lt _ (by omega))

/-- Elements in a block that a stretch keeps. -/
theorem els_blk (E1 : Eff c K' W d d') {b : Region} (hb : b ∈ K') {n : Nat} {f : Nat → E} (h : ElemsAt d b.1 n f) (hn : 24 * n ≤ b.2) : ElemsAt d' b.1 n f := fun i hi ↦ Rows.ElemAt.congr (h i hi) fun t ht ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact E1.blk hb _ (inRange_of_lt _ (by omega))

omit [Kraken.Labels] in
theorem twF_le : ∀ p ∈ twF c P rw' T Q Eb s np nr, p.1 ≤ 2432 := by simp [twF, twL]

theorem twF_eff (E1 : Eff c K' [(0, 16)] d d') {m m' : MachineData} (hd : m.dmem = d) (hd' : m'.dmem = d') (h : ∀ p ∈ twF c P rw' T Q Eb s np nr, FW c.m0 m p.1 p.2) : ∀ p ∈ twF c P rw' T Q Eb s np nr, FW c.m0 m' p.1 p.2 := fun p hp ↦ by
  subst hd hd'
  refine (h p hp).of_agree fun i hi ↦ E1 _ (.inl ⟨p.1 + 16 + i, ?_, fun ab hab hin ↦ ?_, ?_⟩)
  · have := twF_le p hp; omega
  · obtain rfl := List.mem_singleton.mp hab
    have : p.1 + 16 + i < 16 := hin.2
    omega
  · rw [lf_eq, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The result is none of the run's blocks. -/
theorem out_ne {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {b : Region} (hb : b ∈ bl) : (c.out, 456) ≠ b := fun e ↦ by
  subst e
  have h0 : InRange (c.out, 456).1 (c.out, 456).2 c.out := by have := inRange_of_lt c.out (show 0 < 456 by decide); rwa [show c.out + BitVec.ofNat 64 0 = c.out from BitVec.add_zero _] at this
  exact (R.block_off he hb h0).2.2 ⟨_, List.mem_cons_self .., h0⟩

omit [Kraken.Labels] in
/-- Elements of a list at places without repetition are different. -/
theorem nodup_places {α : Type} [Inhabited α] {l : List α} (h : l.Nodup) {is : List Nat} (hi : (is.all fun i ↦ decide (i < l.length)) = true) (hn : is.Nodup) : (is.map fun i ↦ l.getD i default).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb hne e ↦ hne ?_) hn)
  have ha := of_decide_eq_true (List.all_eq_true.mp hi a ha)
  have hb := of_decide_eq_true (List.all_eq_true.mp hi b hb)
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
  have h := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy a b with h' | h' | h'
  · exact absurd e (h a b ha hb h')
  · exact h'
  · exact absurd e.symm (h b a hb ha h')

omit [Kraken.Labels] in
theorem mem_places {α : Type} [Inhabited α] {l : List α} {is : List Nat} (hi : (is.all fun i ↦ decide (i < l.length)) = true) {x : α} (hx : x ∈ is.map fun i ↦ l.getD i default) : x ∈ l := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have ha := of_decide_eq_true (List.all_eq_true.mp hi a ha)
  rw [List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem ha

end

section
variable [Host] {k S' : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {pv : VecHdr} {σ : RtState} {P : Ptrs3} {rw' T Q Eb C w1 : BitVec 64} {s y : E} {np nr : Nat} {cs : List E} {K : List Region} {d0 : DataMem} {sp : Sponge}
  {pf : List UInt8} {f g h : Nat → E} {st s0 : MachineState} {M : MachineState → Prop}

/-- **A walk that writes in the result.** -/
theorem walkR (hp : Placed code k) (he : LEntry c) {i : Nat} (h : AtL k c lines bl sp pf pv σ i st) {cuts : List Nat} (j : Nat) {fx : List Fx} {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {vr : List RegMm} {Ts : List To}
    (hw : ∃ lv, run code jumpTargets cuts i (sS fx [456] [] kn al vr [] [] []) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true) (hT : (fx.all Fx.okB && Ts.all (toOk fx.length 1 j)) = true)
    (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (sE st.data c fx [(c.out, 456)] [] (Host.addrOf (k + j)).toBitVec)) kn)
    (hal : AllOf (fun p ↦ p.1.eval (sE st.data c fx [(c.out, 456)] [] (Host.addrOf (k + j)).toBitVec) = (sE st.data c fx [(c.out, 456)] [] (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (cont : ∀ F ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (sE st.data c fx [(c.out, 456)] [] (Host.addrOf (k + j)).toBitVec) F st st' → Base c lines bl sp pf pv σ F.rsp st'.data →
      (∀ q, F.Heap (sE st.data c fx [(c.out, 456)] [] (Host.addrOf (k + j)).toBitVec) q → Ours c bl q) → Eff c bl ((0, 16) :: F.fr) st.data.dmem st'.data.dmem → Goes k s0 M st') : Goes k s0 M st := by
  have hK0 : KeptB c bl (c.out, 456) := .inr (List.mem_cons_self ..)
  refine h.walkG hp he h.pc j (w := [(c.out, 456)]) (r := []) hw hT ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun b hb ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil) hk hal trivial trivial trivial
    fun F hF st' W b L ↦ cont F hF st' W b (fun q hq ↦ ?_) (walk_eff he h.run L (fun _ hb ↦ .inl hb) fun x hx ↦ ?_)
  · obtain rfl := List.mem_singleton.mp hb
    exact ⟨hK0.reg he h.run h.rsp h.df (show 0 < 456 by decide), fun q hq ↦ .inl (.inl hq)⟩
  · rw [Bool.and_eq_true] at hT
    obtain ⟨b, hb, hq⟩ := sE_heap (w := [(c.out, 456)]) (List.all_eq_true.mp hT.2 F hF) hq
    obtain rfl := List.mem_singleton.mp hb
    exact .inl (.inl hq)
  · obtain rfl := List.mem_singleton.mp hx
    exact ⟨_, hK0, fun hb ↦ out_ne he h.run hb rfl, fun _ h ↦ h⟩

/-- **The value and the instances' weights go to the result** (9845 to 9853). -/
theorem copy (hp : Placed code k) (he : LEntry c) (hmc : MemcpySpec c.rt S') (hS : Fits c S') (H : LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g h 9845 1600 st)
    (cont : ∀ st', CpAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf (ltF g h) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have sb : ∀ b ∈ bE T Q K, b ∈ (w1, 38400) :: bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have t0 : FW c.m0 st.data 1968 c.out.toNat := H.ln.hd.tw (1968, _) (by simp [twL])
  refine walkR hp he A 9853 (fx := [.got "memcpy"]) cpyRun (by decide) trivial ⟨(fe t0).trans ?_, trivial⟩ fun F hF s1 W1 b1 hO E1 ↦ ?_
  · show c.out = c.out + 0#64
    rw [BitVec.add_zero]
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A hO rfl rfl
  have E1 : Eff c ((w1, 38400) :: bC C Eb T Q K) [(0, 16)] st.data.dmem s1.data.dmem := E1
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toCpy.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have l1 := H.ln.eff E1 (by decide) sb
  have v0 := W1.words (2, 48, .vreg .mm1 0) (by simp [toCpy])
  have v1 := W1.words (2, 56, .vreg .mm1 1) (by simp [toCpy])
  have v2 := W1.words (2, 64, fL 192) (by simp [toCpy])
  have e0 : (Sym.vreg .mm1 0).eval (sE st.data c [.got "memcpy"] [(c.out, 456)] [] (Host.addrOf (k + 9853)).toBitVec) = (toF y).c0 := H.v1.1
  have e1 : (Sym.vreg .mm1 1).eval (sE st.data c [.got "memcpy"] [(c.out, 456)] [] (Host.addrOf (k + 9853)).toBitVec) = (toF y).c1 := H.v1.2
  rw [e0] at v0
  rw [e1] at v1
  rw [fe H.ln.kw.y2] at v2
  have val1 : ElemAt s1.data.dmem (c.out + BitVec.ofNat 64 48) y := elem_frame.mpr ⟨v0, v1, v2⟩
  have hN : NoWrap c.out 456 := (he.rsOk (c.out, 456) (List.mem_cons_self ..)).1
  refine memcpyG hmc hS he C1 (b := (c.out, 456)) (t := 72) (o := 5328) (n := 384) rfl ?_ ((g1 (v := .ptr 0 5328) (by simp [toCpy])).trans (ptr0_ev (o := 5328))) (by rw [g1 (r := .rdx) (v := .lit 384) (by simp [toCpy])]; rfl) (by decide) (by decide) (by decide) (show 72 + 384 ≤ 456 by decide)
    fun s2 a2 sv2 E2 off2 cp2 ↦ ?_
  · rw [g1 (r := .rdi) (v := sA (fL 1968) (.lit 72)) (by simp [toCpy]), ToRound.ev_add, fe t0]; rfl
  have E2 := E2 ((w1, 38400) :: bC C Eb T Q K) fun b hb ↦ ⟨.inl hb, out_ne he A.run hb⟩
  refine cont s2 ⟨⟨_, _, _, a2⟩, l1.eff E2 (by decide) sb, (sv2 .rbx rfl).trans ((g1 (v := .reg .rbx) (by simp [toCpy, ProveLayer.same])).trans H.rbx), (sv2 .r14 rfl).trans ((g1 (v := .reg .r14) (by simp [toCpy, ProveLayer.same])).trans H.r14),
    (sv2 .r12 rfl).trans ((g1 (v := .reg .r12) (by simp [toCpy, ProveLayer.same])).trans H.r12), (sv2 .r15 rfl).trans ((g1 (v := fL 1968) (by simp [toCpy])).trans (fe t0)),
    els_blk E2 (List.mem_cons_self ..) (els_blk E1 (List.mem_cons_self ..) H.out (show 24 * 1600 ≤ 38400 by decide)) (show 24 * 1600 ≤ 38400 by decide), Rows.ElemAt.congr val1 fun i hi ↦ ?_, fun i hi ↦ elemAt_iff.mpr fun t ht u hu ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine off2 _ (inRange_of_lt _ (show 48 + i < 456 by omega)) fun hin ↦ ?_
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    have e := congrArg BitVec.toNat e
    unfold NoWrap at hN
    dsimp only at e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e
    omega
  · have := elemAt_iff.mp (l1.kw.mu i hi) t ht u hu
    rw [lf_eq, add3] at this
    rw [add3, ← this, show 72 + 24 * i + (8 * t + u) = 72 + (24 * i + (8 * t + u)) by omega, show 5312 + 16 + 24 * i + (8 * t + u) = 5328 + (24 * i + (8 * t + u)) by omega]
    exact cp2 _ (by omega)

/-- **The result is whole and the batch weights are released** (9853 to 9864). -/
theorem first_free (hp : Placed code k) (he : LEntry c) (hfr : FreeSpec c.rt S') (hS : Fits c S') {bs : List Region} (hbs : ∀ b ∈ (w1, 38400) :: (P.point, 24 * np) :: bs, b ∈ (w1, 38400) :: (Eb, 49152) :: bE T Q K) (hpt : (P.point, 24 * np) ∈ K)
    (H : CpAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf f st) (cont : ∀ st', FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf f 9864 bs st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have sb : ∀ b ∈ bE T Q K, b ∈ (w1, 38400) :: bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  refine walkR hp he A 9864 (fx := [.got "free"]) faRun (by decide) ⟨H.r15.trans ?_, trivial⟩ trivial fun F hF s1 W1 b1 hO E1 ↦ ?_
  · show c.out = c.out + 0#64
    rw [BitVec.add_zero]
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A hO rfl rfl
  have E1 : Eff c ((w1, 38400) :: bC C Eb T Q K) [(0, 16)] st.data.dmem s1.data.dmem := E1
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toFa.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have l1 := H.ln.eff E1 (by decide) sb
  have hh : ∀ j, 48 ≤ j → j < 456 → s1.data.dmem.get? (c.out + BitVec.ofNat 64 j) = st.data.dmem.get? (c.out + BitVec.ofNat 64 j) := fun j h1 h2 ↦ W1.heap (2, [(0, 48)]) (by simp [toFa]) c.out 456 rfl j h2 fun ab hab hin ↦ by
    obtain rfl := List.mem_singleton.mp hab
    have : j < 48 := hin.2
    omega
  have R1 : Res c P w1 s y np nr s1.data.dmem := by
    refine ⟨fun p hp ↦ ?_, Rows.ElemAt.congr H.val fun i hi ↦ ?_, fun i hi ↦ Rows.ElemAt.congr (H.mu i hi) fun t ht ↦ ?_⟩
    · have wd : ∀ {o : Nat} {v : Sym} {n : Nat}, (2, o, v) ∈ toFa.words → n < 2 ^ 64 → v.eval (sE st.data c [.got "free"] [(c.out, 456)] [] (Host.addrOf (k + 9864)).toBitVec) = BitVec.ofNat 64 n → WordAt s1.data.dmem (c.out + BitVec.ofNat 64 o) 8 n := fun h1 h2 h3 ↦ by
        have := W1.words _ h1
        rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
        exact this
      have lt : ∀ {o n : Nat}, FW c.m0 st.data o n → n < 2 ^ 64 := fun h ↦ h.2 ▸ Skip.wordOf_lt8 _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact wd (v := fL 96) (by simp [toFa]) (lt H.ln.kw.np) (fe' H.ln.kw.np)
      · exact wd (v := fL 480) (by simp [toFa]) (lt H.ln.kw.pt) (fe' H.ln.kw.pt)
      · exact wd (v := fL 704) (by simp [toFa]) (lt H.ln.kw.nr) (fe' H.ln.kw.nr)
      · exact wd (v := .lit 1600) (by simp [toFa]) (by decide) rfl
      · exact wd (v := .reg .r12) (by simp [toFa]) w1.isLt (H.r12.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
      · exact wd (v := .lit 1600) (by simp [toFa]) (by decide) rfl
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega) (by omega)
    · rw [add3]; exact hh _ (by omega) (by omega)
  have hnd := run_nodup A.run
  refine freeG hfr hS he C1 (b := (C, 38400)) (bl' := (w1, 38400) :: (Eb, 49152) :: bE T Q K) ((g1 (v := .reg .rbx) (by simp [toFa])).trans H.rbx) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((List.sublist_cons_self _ _).cons_cons _) (fun hm ↦ ?_)
    fun s2 σ2 a2 sv2 E2 ↦ ?_
  · rcases List.mem_cons.mp hm with e | hm
    · exact (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
    · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hm
  have Eo := E2 [(c.out, 456)] fun b hb ↦ .inr (by obtain rfl := List.mem_singleton.mp hb; exact List.mem_cons_self ..)
  have E2 := E2 ((w1, 38400) :: (Eb, 49152) :: bE T Q K) fun _ h ↦ .inl h
  have l2 := l1.eff E2 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine cont s2 ⟨⟨_, _, _, _, a2, hbs⟩, fun p hp ↦ ?_, (sv2 .r14 rfl).trans ((g1 (v := .reg .r14) (by simp [toFa, ProveLayer.same])).trans H.r14), fun h ↦ absurd h (by decide), R1.same fun q hq ↦ Eo.blk (List.mem_singleton_self _) q hq,
    els_blk E2 (List.mem_cons_self ..) (els_blk E1 (List.mem_cons_self ..) H.out (show 24 * 1600 ≤ 38400 by decide)) (show 24 * 1600 ≤ 38400 by decide), fun q ⟨b, hb, hq⟩ ↦ l2.hd.kept q ⟨b, by rw [List.mem_singleton.mp hb]; exact hpt, hq⟩⟩
  simp only [twF, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  exacts [l2.kw.eb, l2.kw.q, l2.kw.cap, l2.hd.tw p hp]

omit [Host] in
theorem gotFree : (Fx.got "free").okB = true := by decide

set_option maxHeartbeats 1000000 in
/-- **A release.** -/
theorem FrAt.free (hp : Placed code k) (he : LEntry c) (hfr : FreeSpec c.rt S') (hS : Fits c S') {x : Nat × Nat × Nat × Option (Nat × Nat)} (hx : x ∈ frees) {b : Region} {bs : List Region} (hb : FreeOf c P rw' T Q Eb s np nr x b)
    (hnd : ((w1, 38400) :: (P.point, 24 * np) :: b :: bs).Nodup) (H : FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf f x.1 (b :: bs) st) (cont : ∀ st', FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf f x.2.1 bs st' → Goes k s0 M st') : Goes k s0 M st := by
  have hw := ranOk_get (List.all_eq_true.mp frRun x hx)
  have hr : 9868 < x.2.1 → 9864 < x.1 := (by decide : ∀ x ∈ frees, 9868 < x.2.1 → 9864 < x.1) x hx
  obtain ⟨i, j, o, gd⟩ := x
  obtain ⟨lines, pv, σ, bl, A, hbl⟩ := H.at_
  have hq := hb.2
  refine walkO hp he A j (fx := [.got "free"]) [] [] (nw := 0) hw ?_ rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) ?_ trivial trivial ?_ trivial fun F hF s1 W1 b1 E1 ↦ ?_
  · simp [toOk, toFr, okStop, Round.retOk, gotFree]
  · dsimp only
    split
    · rename_i h; exact ⟨H.rbx h, trivial⟩
    · trivial
  · cases gd with
    | none => trivial
    | some q =>
      refine ⟨fun u hu ↦ ?_, trivial⟩
      have h1 : FW c.m0 st.data q.1 q.2 := H.tw _ (hq q rfl)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have e : (BitVec.ofNat 64 q.2).toNat = q.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h1.2 ▸ Skip.wordOf_lt8 _ _)]
      have h2 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 (q.1 + 16)) 8 (BitVec.ofNat 64 q.2).toNat := by rw [e, ← lf_eq]; exact h1
      exact known_of h2 hu
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toFr i j o).regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have hdi : reg s1.data .rdi = b.1 := by
    have h1 := hb.1
    by_cases h : o = 0
    · subst h
      exact (g1 (r := .rdi) (v := .reg .r14) (by simp [toFr])).trans (H.r14.trans (show b.1 = P.packW from h1).symm)
    · have h2 : FW c.m0 st.data o b.1.toNat := H.tw (o, b.1.toNat) (by dsimp only at h1; rwa [ite_eq_right h] at h1)
      exact (g1 (r := .rdi) (v := fL o) (by simp [toFr, h])).trans (oE_fl (w := []) (r := []) h2)
  have hnd' := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd'.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hbb : b ∈ bl := hbl b (by simp)
  have hN := run_nodup A.run
  refine freeG hfr hS he C1 hdi hbb (bl' := bl.erase b) List.erase_sublist (fun h ↦ (List.Nodup.mem_erase_iff hN).mp h |>.1 rfl) fun s2 σ2 a2 sv2 E2 ↦ ?_
  have mem' : ∀ b' ∈ (w1, 38400) :: (P.point, 24 * np) :: bs, b' ∈ bl.erase b := fun b' h ↦ by
    have hne : b' ≠ b := by
      rintro rfl
      rcases List.mem_cons.mp h with rfl | h
      · exact hnd'.1 (by simp)
      rcases List.mem_cons.mp h with rfl | h
      · exact hnd2.1 (by simp)
      · exact hnd3.1 h
    refine (List.mem_erase_of_ne hne).mpr (hbl b' ?_)
    simp only [List.mem_cons] at h ⊢
    tauto
  have hK : ∀ {l : List Region}, (∀ b' ∈ (w1, 38400) :: (P.point, 24 * np) :: bs, b' ∈ l) → ∀ b' ∈ [(c.out, 456), (w1, 38400), (P.point, 24 * np)], KeptB c l b' := fun hl b' h ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [.inr (List.mem_cons_self ..), .inl (hl _ (by simp)), .inl (hl _ (by simp))]
  have E1 : Eff c [(c.out, 456), (w1, 38400), (P.point, 24 * np)] [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun b' h ↦ ⟨hK (fun b' h ↦ List.mem_of_mem_erase (mem' b' h)) b' h, fun _ h ↦ absurd h List.not_mem_nil⟩
  have E2 := E2 _ (hK mem')
  refine cont s2 ⟨⟨_, _, _, _, a2, mem'⟩, twF_eff E2 rfl rfl (twF_eff E1 rfl rfl H.tw), (sv2 .r14 rfl).trans ((g1 (v := .reg .r14) (by simp [toFr, ProveLayer.same])).trans H.r14), fun h ↦ (sv2 .rbx rfl).trans ((g1 (v := .label "free") ?_).trans rfl),
    H.res.same fun q hq ↦ (E2.blk (b := (c.out, 456)) (by simp) q hq).trans (E1.blk (b := (c.out, 456)) (by simp) q hq), els_blk E2 (b := (w1, 38400)) (by simp) (els_blk E1 (b := (w1, 38400)) (by simp) H.out (show 24 * 1600 ≤ 38400 by decide)) (show 24 * 1600 ≤ 38400 by decide), fun q hq ↦ ?_⟩
  · have := hr h
    dsimp only at this
    simp [toFr, this]
  · obtain ⟨b', hb', hin⟩ := hq
    obtain rfl := List.mem_singleton.mp hb'
    exact (E2.blk (by simp) q hin).trans ((E1.blk (by simp) q hin).trans (H.pt q ⟨_, List.mem_singleton_self _, hin⟩))

/-- **All releases but the first**, in the code's order. -/
theorem frees_all (hp : Placed code k) (he : LEntry c) (hfr : FreeSpec c.rt S') (hS : Fits c S') : ∀ {xs : List (Nat × Nat × Nat × Option (Nat × Nat))} {bs : List Region} {i : Nat} {st : MachineState}, (∀ x ∈ xs, x ∈ frees) → links i xs = true →
    List.Forall₂ (FreeOf c P rw' T Q Eb s np nr) xs bs → ((w1, 38400) :: (P.point, 24 * np) :: bs).Nodup → FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf f i bs st →
    (∀ st', FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf f 9927 [] st' → Goes k s0 M st') → Goes k s0 M st := by
  intro xs bs i st hx hl h2
  induction h2 generalizing i st with
  | nil => intro _ H cont; obtain rfl : i = 9927 := of_decide_eq_true hl; exact cont st H
  | @cons x b xs bs h1 _ ih =>
    intro hnd H cont
    rw [links, Bool.and_eq_true] at hl
    obtain rfl : x.1 = i := of_decide_eq_true hl.1
    have n1 := List.nodup_cons.mp hnd
    have n2 := List.nodup_cons.mp n1.2
    have n3 := List.nodup_cons.mp n2.2
    refine FrAt.free hp he hfr hS (hx x (List.mem_cons_self ..)) h1 hnd H fun st' H' ↦ ih (fun x h ↦ hx x (List.mem_cons_of_mem _ h)) hl.2 (List.nodup_cons.mpr ⟨fun h ↦ n1.1 ?_, List.nodup_cons.mpr ⟨fun h ↦ n2.1 (List.mem_cons_of_mem _ h), n3.2⟩⟩) H' cont
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

omit [Host] in
/-- **The releases are of the run's blocks.** -/
theorem frees_bl : List.Forall₂ (FreeOf c P rw' T Q Eb s np nr) frees (relBl P rw' T Q Eb) := by
  have N : ∀ {i j o : Nat} {b : Region}, o ≠ 0 → (o, b.1.toNat) ∈ twF c P rw' T Q Eb s np nr → FreeOf c P rw' T Q Eb s np nr (i, j, o, none) b := fun h h1 ↦ ⟨by dsimp only; rw [ite_eq_right h]; exact h1, fun _ h ↦ by cases h⟩
  have G : ∀ {i j o : Nat} {q : Nat × Nat} {b : Region}, o ≠ 0 → (o, b.1.toNat) ∈ twF c P rw' T Q Eb s np nr → q ∈ twF c P rw' T Q Eb s np nr → FreeOf c P rw' T Q Eb s np nr (i, j, o, some q) b := fun h h1 h2 ↦
    ⟨by dsimp only; rw [ite_eq_right h]; exact h1, fun _ h ↦ by cases h; exact h2⟩
  refine .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (N ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons (N ?_ ?_) <|
    .cons (G ?_ ?_ ?_) <| .cons (G ?_ ?_ ?_) <| .cons ⟨rfl, fun _ h ↦ by cases h⟩ <| .cons (N ?_ ?_) <| .cons (G ?_ ?_ ?_) .nil
  all_goals first | decide | simp [twF, twL]

/-- **From the next claim's weights to the function's end** (9845 to 9927). -/
theorem to_leave (hp : Placed code k) (he : LEntry c) (hmc : MemcpySpec c.rt S') (hfr : FreeSpec c.rt S') (hS : Fits c S') (hK : K = P.blocks np ++ [(rw', 38400)]) (H : LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g h 9845 1600 st)
    (cont : ∀ st', FrAt k c P rw' T Q Eb w1 s y np nr d0 sp pf (ltF g h) 9927 [] st' → Goes k s0 M st') : Goes k s0 M st := by
  refine copy hp he hmc hS H fun s1 H1 ↦ ?_
  obtain ⟨_, _, _, A⟩ := H1.at_
  have hN := run_nodup A.run
  have hN' : ((w1, 38400) :: (Eb, 49152) :: bE T Q K).Nodup := hN.sublist ((List.sublist_cons_self _ _).cons_cons _)
  have : Inhabited Region := ⟨(0, 0)⟩
  have e : (w1, 38400) :: (P.point, 24 * np) :: relBl P rw' T Q Eb = [0, 11, 1, 3, 2, 16, 12, 13, 14, 15, 10, 9, 7, 8, 5, 6, 4].map fun i ↦ ((w1, 38400) :: (Eb, 49152) :: bE T Q K).getD i default := by subst hK; rfl
  have hl : ([0, 11, 1, 3, 2, 16, 12, 13, 14, 15, 10, 9, 7, 8, 5, 6, 4].all fun i ↦ decide (i < ((w1, 38400) :: (Eb, 49152) :: bE T Q K).length)) = true := by subst hK; rfl
  refine first_free hp he hfr hS (bs := relBl P rw' T Q Eb) (fun b hb ↦ mem_places hl (e ▸ hb)) ?_ H1 fun s2 H2 ↦ frees_all hp he hfr hS (fun _ h ↦ h) (by decide) frees_bl ?_ H2 cont
  · subst hK; simp [Ptrs3.blocks, Ptrs2.blocks]
  · rw [e]; exact nodup_places hN' hl (by decide)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.to_leave
