module

public import ProverAsm.Bus.X64.Products.Build.Tail
import ProverAsm.Bus.X64.Products.Kit.Transcript
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# A tree's levels are built (310 to 1207)

`to_next`: once the levels are made, the runs of ones are freed and the `Vec` of levels goes to its place. `build_rows`: the part `Parts.build`, given the two products (`LastRow`, `RootRow`).
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {B : Bufs} {R : MachineState → Prop} {u : Fin 3} {P : BitVec 64} {lv : Nat → Buf} {xs : Nat → List E}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Built'" => Built rt S σ T pool wp tb cell sc g m0 k
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **The runs of ones are freed and the `Vec` is in its place** (1196 to 310 or 1207). -/
theorem to_next (X : Cx') (F : Built' B u P h0 lines lv xs σ' st) (G : Filled g m0 u P h0) (b128 : FW m0 h0 128 u.val) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + if u.val = 2 then 1207 else 310) → Hold' (wrT u.val) (lvOwn g.D P lv ++ rest B g u) st.data.dmem lines (depth m0) (lvOwn g.D P lv ++ rest B g u) σ'' st'.data → Lev g.D st'.data.dmem P lv xs →
      (Buf.mk P (g.D + 1)).At st'.data.dmem (gf m0 (672 + 24 * u.val)) (g.D + 1) → FW m0 st'.data 128 (u.val + 1) → reg st'.data .rax = BitVec.ofNat 64 (96 * (u.val + 1)) → reg st'.data .r15 = BitVec.ofNat 64 (2 ^ 59) → Reaches s0 st' →
        Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hu := u.isLt
  have hsy : "free" ∈ runtimeSyms := by decide
  have Q := F.hold
  have f0 : ∀ {o v : Nat}, clear wrC o = true → o + 8 ≤ 3072 → FW m0 h0 o v → FW m0 st.data o v := fun h1 h2 h3 ↦ Q.frame.word h1 h2 h3
  have hk := Q.kept.perm (own' := (bufOf (g.bufs u).ones).block 16 ++ (lvOwn g.D P lv ++ rest B g u)) (by
    rw [restO, List.perm_iff_count]; intro x; simp only [List.count_append]; omega)
  have hnd := own_nodup hk
  have Q0 : Hold' (wrT u.val) (lvOwn g.D P lv ++ rest B g u) st.data.dmem lines (depth m0) _ σ' st.data := Hold.start hk Q.rbp fun b hb ↦ List.mem_append_right _ hb
  have lp := own_live hk (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self) : (P, 24 * (g.D + 1)) ∈ _)
  simp only at lp
  have hones : (g.bufs u).ones.2 < 2 ^ 64 := word_lt G.w512
  have hwT : within wrB (wrT u.val) = true := by have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
                                                 rcases this with h | h | h <;> rw [h] <;> decide
  have wl : ∀ i, walkOk ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [297] last wLast = true ∧ staysB (wrT i) wLast = true := fun i ↦ ⟨last_ok.1, by
    have h := last_ok.2
    unfold staysB at h ⊢
    refine List.all_eq_true.mpr fun w hw ↦ ?_
    have h1 := List.all_eq_true.mp h w hw
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
    refine h1.imp_right fun h2 ↦ ⟨h2.1, ?_⟩
    have h3 := h2.2
    unfold within at h3 ⊢
    refine List.all_eq_true.mpr fun r hr ↦ ?_
    have h4 := List.all_eq_true.mp h3 r hr
    simp only [Bool.or_eq_true] at h4 ⊢
    exact h4.imp_right fun h5 ↦ by
      obtain ⟨r', hr', h6⟩ := List.any_eq_true.mp h5
      exact List.any_eq_true.mpr ⟨r', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'), h6⟩⟩
  -- the end: the `Vec`'s three words go to their place
  have fin : ∀ {i : Nat} {st1 : MachineState} {σ1 : RtState}, i ∈ [297, 1206] → st1.pc = Host.addrOf (k + i) → Hold' (wrT u.val) (lvOwn g.D P lv ++ rest B g u) st.data.dmem lines (depth m0) (lvOwn g.D P lv ++ rest B g u) σ1 st1.data →
      FW m0 st1.data 1808 (g.D + 1) → FW m0 st1.data 1816 P.toNat → FW m0 st1.data 1824 (g.D + 1) → FW m0 st1.data 128 u.val → FW m0 st1.data 352 (96 * (u.val + 1)) → reg st1.data .r15 = BitVec.ofNat 64 (2 ^ 59) → Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := by
    intro i st1 σ1 hi hpc1 Q1 w1 w2 w3 w4 w5 r15 hs1
    have hrs : (next i u.val).regions (ghosts m0 [0, 0, BitVec.ofNat 64 (g.D + 1), P, BitVec.ofNat 64 (g.D + 1)]) = frameReg m0 :: [] := rfl
    refine Q1.walk H X.placed (next_ok u.val hu i hi) (fs := [(1808, .var 20), (1816, .var 21), (1824, .var 22), (128, .lit u.val), (352, .lit (96 * (u.val + 1)))]) (ms := []) (c := (0, 0)) (bs := [(1808, 16)]) (bd := []) ⟨rfl, rfl, rfl, by decide⟩ hrs
      (fun _ h ↦ by cases h) .nil hpc1 trivial ⟨at_num w1, w2, at_num w3, at_num w4, at_num w5, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
      (fun w hw p hp ↦ by rw [List.mem_singleton.mp hw] at hp; cases hp) hs1 ⟨fun st2 G2 hs2 hlv2 ↦ ?_, trivial⟩
    obtain ⟨Q2, sm2⟩ := hlv2 rfl
    obtain ⟨-, -, -, r2, v, -⟩ := G2.live rfl
    obtain ⟨v1, v2, v3, v4, -⟩ := v
    have n1 : ((Sym.var 20).eval ((next i u.val).envAt k (ghosts m0 [0, 0, BitVec.ofNat 64 (g.D + 1), P, BitVec.ofNat 64 (g.D + 1)]) st1.data)).toNat = g.D + 1 := nat64 (by omega)
    have n2 : ((Sym.lit (u.val + 1)).eval ((next i u.val).envAt k (ghosts m0 [0, 0, BitVec.ofNat 64 (g.D + 1), P, BitVec.ofNat 64 (g.D + 1)]) st1.data)).toNat = u.val + 1 := nat64 (by omega)
    refine cont st2 σ1 ?_ Q2 (F.lev.keep fun b hb ↦ Q2.same b (List.mem_append_left _ hb)) ⟨usizeAt_of_wordAt (n1 ▸ v2) (by show g.D + 1 < 2 ^ 64; omega), usizeAt_of_wordAt (by rw [show off (gf m0 (672 + 24 * u.val)) 8 = gf m0 (680 + 24 * u.val) by rw [off, ← gf_add]; congr 1; omega]; exact v3) P.isLt,
      usizeAt_of_wordAt (by rw [show off (gf m0 (672 + 24 * u.val)) 16 = gf m0 (688 + 24 * u.val) by rw [off, ← gf_add]; congr 1; omega]; exact n1 ▸ v4) (by show g.D + 1 < 2 ^ 64; omega), le_rfl, by show g.D + 1 < 2 ^ 63; omega, lp.2.2.1, ?_⟩ (n2 ▸ v1) r2.1 (r2.2.2.1.trans r15) hs2
    · exact G2.stop _ rfl
    · exact G.al
  have hrs : last.regions (ghosts m0 [gotAddr "free", 0, BitVec.ofNat 64 (g.D + 1), P, BitVec.ofNat 64 (g.D + 1), BitVec.ofNat 64 (g.bufs u).ones.2, (g.bufs u).ones.1]) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  refine Q0.walk H X.placed (wl u.val) (fs := [(1472, .var 20), (1480, .var 21), (1488, .var 22), (512, .var 23), (80, .var 24)]) (ms := [⟨1, 0, 8, .label "free"⟩]) (c := (0, 0)) (bs := [(1808, 16)]) (bd := []) ⟨rfl, rfl, rfl, by decide⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hk hsy) (List.pairwise_singleton _ _) F.pc trivial
    ⟨at_num (f0 rfl (by decide) G.w1472), f0 rfl (by decide) G.w1480, at_num (f0 rfl (by decide) G.w1488), at_num (f0 rfl (by decide) G.w512), f0 rfl (by decide) G.w80, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact at_word (i := 0) hrs rfl (by rw [BitVec.add_zero]; exact got_label hk hsy) rfl) ⟨base_at (i := 0) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
    (fun w hw p hp ↦ by simp only [wLast, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  all_goals
    have hz : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (g.bufs u).ones.2) (BitVec.ofNat 64 0) = _ := G1.conds.1
    have hz := cmp_eq hones (by decide) hz
    obtain ⟨Q1, -⟩ := hlv1 rfl
    obtain ⟨-, f1, -, r1, v, -⟩ := G1.live rfl
    obtain ⟨v1, v2, v3, -⟩ := v
    have n1 : (BitVec.ofNat 64 (g.D + 1)).toNat = g.D + 1 := nat64 (by omega)
    have v1 : FW m0 st1.data 1808 (g.D + 1) := n1 ▸ v1
    have v2 : FW m0 st1.data 1816 P.toNat := v2
    have v3 : FW m0 st1.data 1824 (g.D + 1) := n1 ▸ v3
  · have h0 : (g.bufs u).ones.2 = 0 := of_decide_eq_true hz.symm
    rw [block_nil (b := bufOf (g.bufs u).ones) h0, List.nil_append] at Q1
    exact fin (i := 297) (by decide) (G1.stop _ rfl) Q1 v1 v2 v3 (f1.word rfl (by decide) (f0 rfl (by decide) b128)) (f1.word rfl (by decide) (f0 rfl (by decide) G.w352)) (r1.2.1.trans F.r15) hs1
  · have h0 : (g.bufs u).ones.2 ≠ 0 := of_decide_eq_false hz.symm
    have hst1 := G1.stop _ rfl
    rw [block_one (b := bufOf (g.bufs u).ones) h0] at Q1
    refine Hold.free (c := ((g.bufs u).ones.1, 16 * (g.bufs u).ones.2)) (own := lvOwn g.D P lv ++ rest B g u) H X.fre X.room Q1 (List.nodup_cons.mp (own_nodup Q1.kept)).1 hst1.1 r1.1 hs1 fun st2 σ2 Q2 ha ↦ ?_
    exact fin (i := 1206) (by decide) (ha.pc.trans hst1.2) Q2 (ha.frame.word rfl (by decide) v1) (ha.frame.word rfl (by decide) v2) (ha.frame.word rfl (by decide) v3) (ha.frame.word rfl (by decide) (f1.word rfl (by decide) (f0 rfl (by decide) b128)))
      (ha.frame.word rfl (by decide) (f1.word rfl (by decide) (f0 rfl (by decide) G.w352))) ((ha.regs .r15 rfl).trans (r1.2.2.1.trans F.r15)) ha.reach

omit [Host] in
/-- The leaves of a tree that is not built yet are as they were. -/
theorem leaves_same {d d' : DataMem} {v : Fin 3} (hv : u.val < v.val) (h : LeavesAt d (off (reg m0 .rsi) (leavesBytes * v.val)) (g.bufs v) (g.leaves v)) (ho : OwnSame (rest B g u) d d')
    (hw : ∀ q, InRegions (Kit.written g m0) q → d'.get? q = d.get? q) : LeavesAt d' (off (reg m0 .rsi) (leavesBytes * v.val)) (g.bufs v) (g.leaves v) := by
  have hm : ∀ b ∈ (g.bufs v).blocks, b ∈ rest B g u := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by
    rw [ite_eq_right fun e ↦ by rw [e] at hv; omega, ite_eq_right (by omega)]; exact hb⟩))
  obtain ⟨s1, s2, s3⟩ := leaf_srcs h
  have s4 : (g.leaves v).ones.length ≤ (g.bufs v).ones.2 := by
    obtain ⟨-, -, -, ⟨c, a, -, -, b, -⟩, a', -⟩ := h
    rw [← UsizeAt.unique a a']; exact b
  have blk : ∀ {b : Buf} {z n : Nat}, (∀ x ∈ b.block z, x ∈ (g.bufs v).blocks) → n ≤ b.cap → ∀ x, InRange b.ptr (z * n) x → d'.get? x = d.get? x := fun {b z n} hb hn x hx ↦ by
    by_cases h0 : b.cap = 0
    · rw [show n = 0 by omega] at hx; exact absurd hx (Nat.not_lt_zero _)
    · exact ho _ (hm _ (hb _ (by rw [block_one h0]; exact List.mem_cons_self))) x (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _ hn))
  have eb := bufs_blocks (g.bufs v)
  refine LeavesAt.keep (R := fun x ↦ d'.get? x ≠ d.get? x) h (fun x hx ↦ not_not.mp hx) fun x ⟨r, hr, hx⟩ _ hne ↦ hne ?_
  simp only [leavesFoot, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · refine hw x ⟨(reg m0 .rsi, 288), List.mem_append_left _ (.tail _ (.head _)), ?_⟩
    obtain ⟨r, hr, rfl⟩ := inr_off hx
    have := v.isLt
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by show 96 * v.val + r < 288; simp only at hr; omega)
  · exact blk (b := bufOf (g.bufs v).values) (fun y hy ↦ by rw [eb]; exact List.mem_append_left _ hy) s1.le x hx
  · exact blk (b := bufOf (g.bufs v).fours) (fun y hy ↦ by rw [eb]; exact List.mem_append_right _ (List.mem_append_left _ hy)) s2.le x hx
  · exact blk (b := bufOf (g.bufs v).sixteens) (fun y hy ↦ by rw [eb]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hy))) s3.le x hx
  · exact blk (b := bufOf (g.bufs v).ones) (fun y hy ↦ by rw [eb]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hy))) s4 x hx

omit [Host] in
/-- What a tree's stretch writes of the frame, and what it leaves. -/
theorem wr_ok : ∀ t < 3, within (wrB ++ (wrC ++ wrT t)) (wrT t) = true ∧ (fixedOffs.all fun o ↦ clear (wrT t) o && Nat.ble (o + 8) 3072) = true ∧ (∀ o ∈ [32, 328, 576, 600, 280, 288, 608, 2208, 2608], clear (wrT t) o = true) ∧ ∀ v < t, clear (wrT t) (672 + 24 * v) 24 = true := by decide

set_option maxHeartbeats 2000000 in
/-- **A tree's levels are built** (`Parts.build`), given the two products of scalars. -/
theorem build_rows (X : Cx') (D : Dx rt S Sd cell sc.off) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre rt Sr cur) (ProductsIntoPost Sr cur)) (hrow : LastRow rt S σ T pool wp tb cell sc g m0 k)
    (hroot : RootRow rt S σ T pool wp tb cell sc g m0 k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) :
    ∀ t < 3, Part k 310 (Build rt S σ T pool wp tb cell sc g m0 t) fun st ↦ if t = 2 then At k 1207 (Root rt S σ T pool wp tb cell sc g m0) st else At k 310 (Build rt S σ T pool wp tb cell sc g m0 (t + 1)) st := by
  rintro t ht m ⟨σ', lines, B, h⟩
  let u : Fin 3 := ⟨t, ht⟩
  have H := X.home
  have hps := psIn g m0
  obtain ⟨hw, hfx, hcl, hbt⟩ := wr_ok t ht
  have h : BuildHead rt S σ T pool wp tb cell sc g m0 u.val σ' lines B m := h
  refine to_asked X u (st := ⟨m, Host.addrOf (k + 310)⟩) h rfl (Reaches.refl _) (fun _ h ↦ .inr h) fun st1 σ1 P p1 Q1 F1 r13 hs1 ↦ ?_
  refine to_empty X u h p1 Q1 F1 r13 hs1 fun st2 p2 Q2 l2 F2 hs2 ↦ ?_
  have fr : ∀ {o v : Nat}, clear wrB o = true → o + 8 ≤ 3072 → FW m0 m o v → FW m0 st2.data o v := fun h1 h2 h3 ↦ Q2.frame.word h1 h2 h3
  have b120 := fr rfl (by decide) h.fixed.depth
  obtain ⟨s1, s2, s3⟩ := leaf_srcs (h.left u le_rfl)
  have eb := bufs_blocks (g.bufs u)
  have hsrc : ∀ {b : Buf} {xs : List E}, Src m.dmem b xs → (∀ x ∈ b.block 24, x ∈ (g.bufs u).blocks) → Src st2.data.dmem b xs := fun h hb ↦ h.keep Q2.same fun x hx ↦ List.mem_append_left _ (hb x hx)
  refine to_top X u p2 Q2 l2 F2 b120 ⟨hsrc s1 fun x hx ↦ by rw [eb]; exact List.mem_append_left _ hx, hsrc s2 fun x hx ↦ by rw [eb]; exact List.mem_append_right _ (List.mem_append_left _ hx),
    hsrc s3 fun x hx ↦ by rw [eb]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))⟩ hs2 fun st3 σ3 i3 lv3 xs3 t3 hs3 ↦ ?_
  refine to_low X D hpi hrow F2.w464 (fr rfl (by decide) h.fixed.inTask) b120 (fun _ h ↦ .inr h) (fun st4 σ4 lines4 i4 lv4 xs4 t4 hi4 hs4 ↦ ?_) (g.D + 1) i3 (by omega) st3 σ3 lines lv3 xs3 t3 hs3
  refine to_built X hroot t4 hi4 F2.w464 (fr rfl (by decide) h.depth3) hs4 (fun _ h ↦ .inr h) fun st5 σ5 lines5 lv xs F5 hs5 ↦ ?_
  refine to_next X F5 F2 (fr rfl (by decide) h.index) hs5 fun st6 σ6 p6 Q6 l6 at6 w128 rax r15 hs6 ↦ .done _ (.inl ?_)
  -- from the head to here
  have frA : FrSame m0 (wrT t) m.dmem st6.data.dmem := (Q2.frame.trans (F5.hold.frame.trans Q6.frame)).mono hw
  have i1 : ∀ b ∈ rest B g u, b ∈ (g.bufs u).blocks ++ rest B g u := fun _ h ↦ List.mem_append_right _ h
  have i2 : ∀ b ∈ rest B g u, b ∈ restO B g u := fun _ h ↦ List.mem_append_right _ h
  have i3 : ∀ b ∈ rest B g u, b ∈ lvOwn g.D P lv ++ rest B g u := fun _ h ↦ List.mem_append_right _ h
  have ownA : OwnSame (rest B g u) m.dmem st6.data.dmem := (Q2.same.sub i1).trans ((F5.hold.same.sub i2).trans (Q6.same.sub i3))
  have wrA : ∀ q, InRegions (Kit.written g m0) q → st6.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (Q6.written q hq).trans ((F5.hold.written q hq).trans (Q2.written q hq))
  have pin : ∀ b ∈ B.proof.block 1, b ∈ rest B g u := fun _ h ↦ List.mem_append_right _ h
  have tr := Q6.transcript H hps hop (F5.hold.transcript H hps hop (Q2.transcript H hps hop h.transcript fun b hb ↦ i1 b (pin b hb)) fun b hb ↦ i2 b (pin b hb)) fun b hb ↦ i3 b (pin b hb)
  have w : ∀ {o v : Nat}, o ∈ [32, 328, 576, 600, 280, 288, 608, 2208, 2608] → o + 8 ≤ 3072 → FW m0 m o v → FW m0 st6.data o v := fun h1 h2 h3 ↦ frA.word (hcl _ h1) h2 h3
  have fx := h.fixed.keep (m' := st6.data) frA hfx ownA fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)
  let B' := setTree B u g.D P lv
  have fx' : Fixed tb g m0 B' st6.data := ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩
  have kp : ProductsKept rt S σ T pool wp tb cell sc g m0 σ6 lines5 (B'.blocksAt g (t + 1)) st6.data := (kept_body H).mpr (Q6.kept.perm (blocksAt_next B g u P lv))
  have bt : ∀ v : Fin 3, v.val < t + 1 → TreeAt g m0 B' (672 + 24 * v.val) (g.D + 1) v st6.data := fun v hv ↦ by
    by_cases e : v = u
    · subst e; exact treeAt_of l6 F5.has at6
    · have hlt : v.val < t := by have : v.val ≠ t := fun h ↦ e (Fin.ext h); omega
      have h1 := (h.built v hlt).keep (m' := st6.data) (own := rest B g u) (frA.ag (hbt v.val hlt) (by have := v.isLt; omega)) ownA fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by
        rw [ite_eq_right e, ite_eq_left (show v.val < u.val from hlt)]; exact hx⟩))
      obtain ⟨e1, e2⟩ := setTree_ne B e g.D P lv
      exact ⟨by show (B'.outer v).At _ _ _; rw [e1]; exact h1.outer, fun i hi ↦ by rw [e1, e2]; exact h1.levels i hi⟩
  by_cases h2 : t = 2
  · beta_reduce
    rw [ite_eq_left h2]
    refine ⟨by rw [p6]; exact congrArg (fun n ↦ Host.addrOf (k + n)) (ite_eq_left h2), σ6, lines5, B', ⟨?_, Q6.rbp, r15, fx', w (by decide) (by decide) h.stored, w (by decide) (by decide) h.depth3, w (by decide) (by decide) h.rounds, fun v ↦ bt v (by have := v.isLt; omega), tr⟩⟩
    have := kp
    rw [h2, blocksAt_three] at this
    exact this
  · beta_reduce
    rw [ite_eq_right h2]
    exact ⟨by rw [p6]; exact congrArg (fun n ↦ Host.addrOf (k + n)) (ite_eq_right h2), σ6, lines5, B', ⟨by omega, kp, Q6.rbp, rax, r15, fx', w128, w (by decide) (by decide) h.leaves, w (by decide) (by decide) h.stored, w (by decide) (by decide) h.depth3,
      w (by decide) (by decide) h.depth112, w (by decide) (by decide) h.depth124, w (by decide) (by decide) h.depthNeg, w (by decide) (by decide) h.outerBytes, w (by decide) (by decide) h.outerLen, w (by decide) (by decide) h.rounds, bt,
      fun v hv ↦ leaves_same (u := u) (by show t < v.val; omega) (h.left v (by show t ≤ v.val; omega)) ownA wrA, tr⟩⟩

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.build_rows
