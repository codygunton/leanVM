module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Grow
public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Children.Walks
import all ProverAsm.Bus.X64.Products.Children.Walks
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The next point's buffer (2998 to 3015)

- `ask_point`: the allocation of the next point's buffer.
- `old_point`: the two challenges go there, and the old point's buffer is freed.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.Begin (eq64 add64 mul64 ofNat_word)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the code writes up to the head of the next step. -/
def pointL : List (Nat × Nat) := [(672, 768), (1472, 1496), (2944, 3016), (488, 512), (80, 88), (32, 40), (2880, 2888)]

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {Q : MachineState → Prop} {hold l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
theorem zero64 {n : Nat} (h : n < 2 ^ 64) {t : Bool} (e : CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = t) : t = decide (n = 0) := (eq64 e).trans (by
  congr 1
  rw [← BitVec.toNat_inj, ofNat_word h]
  rfl)

omit [Host] in
theorem and_self64 (x : BitVec 64) : BinOp.and.apply .W64 x x = x := by simp [BinOp.apply, low, ext]

variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
include H hp

/-- **The next point's buffer** (2998 to 3002), or a refused allocation. -/
theorem ask_point (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Path' pointL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + 2998)) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' q, st'.pc = Host.addrOf (k + 3002) → q ≠ 0 → q.toNat % 8 = 0 → Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: l2) σ'' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem →
      reg st'.data .rax = q → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  have hrs : atM.regions (ghosts m0 [gotAddr "malloc"]) = frameReg m0 :: [(gotAddr "malloc", 8)] := rfl
  refine P.run H (psIn g m0) hp wM hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ hs ⟨⟨0, [], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 _ ↦ ?_⟩, trivial⟩
  · rw [List.mem_singleton.mp hp']
    exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
  · rw [List.mem_singleton.mp hw', base_at (i := 0) hrs rfl, BitVec.add_zero]
    exact got_label P.kept hsy
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  have hdi := tmpl_reg hl (show wM.S0.reg .rdi = some (.lit 48) by decide +kernel)
  refine malloc_step H hmal hSr P1.kept hl.2.2.1 (n := 48) (by rw [hdi]; rfl) (by decide) hs1 fun st2 σ2 own' hc hk ha ↦ ?_
  have ho : ∀ b ∈ hold, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ P1.mem hb
  have hpc2 := ha.pc.trans hl.2.2.2
  -- what the answer's walk starts from
  have hrs2 : atM0.regions (ghosts m0 [0, reg st2.data .rax]) = frameReg m0 :: [] := rfl
  have T2 : (∀ b ∈ pv.block 1, b ∈ own') → TranscriptIn σ2 st2.data.dmem (reg m0 .rdx) g.ps sp bytes pv := fun h ↦
    tr_after H (psIn g m0) hop P1.tr hk ha fun b hb ↦ ⟨h b hb, List.mem_append_left _ (List.mem_append_right _ hb)⟩
  rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
  · refine tmpl_walk H hk hp wM0 hrs2 (fun _ hr ↦ by cases hr) .nil hpc2 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) ⟨rfl, trivial, trivial⟩ (Reaches.refl _) ⟨fun st3 hl3 hr3 ↦ .done _ (stop _ ?_), fun st3 hl3 _ ↦ ?_, trivial⟩
    · simp only [atM0, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
      · rfl
    · refine lib_stop (i := 2999) (l := "malloc@GOTPCREL") (by decide +kernel) rfl ?_ (.inr ⟨hl3.2.2.1, why⟩)
      rw [← hl.2.2.2]
      exact ha.answered _ hx _ hr3
    · have := eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false from hl3.2.1.1)
      rw [and_self64, hx] at this
      exact absurd this (by decide)
  · have hperm : (l1 ++ pv.block 1 ++ ((reg st2.data .rax, 48) :: l2)).Perm ((reg st2.data .rax, 48) :: (l1 ++ pv.block 1 ++ l2)) := List.perm_middle
    have P2 : Path' pointL hold h0 lines (depth m0) l1 ((reg st2.data .rax, 48) :: l2) σ2 pv sp bytes st2.data := P1.after (hk.perm hperm) ha rfl (fun _ h ↦ h) ho (fun b hb ↦ (List.mem_append.mp (P1.sub b hb)).elim (List.mem_append_left _)
      fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)) (T2 fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb)))
    refine P2.run H (psIn g m0) hp wM0 hrs2 (fun _ hr ↦ by cases hr) .nil hpc2 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) ⟨rfl, trivial, trivial⟩ ha.reach ⟨⟨0, [], depth m0 + 8, by decide +kernel, by omega, fun st3 hl3 _ _ _ _ ↦ ?_⟩, ⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl3 hs3 P3 f3 _ ↦ ?_⟩, trivial⟩
    · simp only [atM0, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
      · rfl
    · have := eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true from hl3.2.1.1)
      rw [and_self64] at this
      exact absurd (of_decide_eq_true this.symm) hx
    · exact cont st3 σ2 _ hl3.2.2 hx (hal 3 (by decide) (by decide)) P3 ((f1.trans ha.frame).trans f3) (tmpl_reg hl3 (show wM0.S1.reg .rax = some (.var 19) by decide +kernel)) hs3

/-- **The two challenges go to the new buffer, and the old point's is freed** (3002 to 3015). -/
theorem old_point (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {q : BitVec 64} {b : Buf} {low high : E}
    (P : Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: (b.block 24 ++ l2)) σ' pv sp bytes st.data) (hhold : ∀ x ∈ hold, x ∈ l1 ++ l2) (hcap : FW m0 st.data 488 b.cap) (hptr : FW m0 st.data 496 b.ptr.toNat)
    (he1 : EsAt st.data.dmem (gf m0 1472) [low]) (he2 : EsAt st.data.dmem (gf m0 672) [high]) (hax : reg st.data .rax = q) (hpc : st.pc = Host.addrOf (k + 3002)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + 3015) → Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: l2) σ'' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → EsAt st'.data.dmem q [low, high] →
      reg st'.data .r15 = q → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hN : b.cap < 2 ^ 64 := hcap.2 ▸ wordOf_lt_pow _ _ 8
  have hnd := own_nodup P.kept
  have hcm : (q, 48) ∈ l1 ++ ((q, 48) :: (b.block 24 ++ l2)) := List.mem_append_right _ List.mem_cons_self
  have hcm' : (q, 48) ∈ l1 ++ pv.block 1 ++ ((q, 48) :: (b.block 24 ++ l2)) := List.mem_append_right _ List.mem_cons_self
  have hnd1 := List.nodup_cons.mp ((List.perm_middle (l₁ := l1 ++ pv.block 1)).nodup_iff.mp hnd)
  have hcn : (q, 48) ∉ hold := fun hx ↦ hnd1.1 (by
    rcases List.mem_append.mp (hhold _ hx) with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h))
  have a1 := fun m hm ↦ es_frame he1 (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  have a2 := fun m hm ↦ es_frame he2 (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  let vs : List (BitVec 64) := [q, gotAddr "free", lwk 0 low, lwk 1 low, lwk 2 low, lwk 0 high, lwk 1 high, lwk 2 high, BitVec.ofNat 64 b.cap, b.ptr]
  have hrs : atM1.regions (ghosts m0 vs) = frameReg m0 :: [(q, 48), (gotAddr "free", 8)] := rfl
  have b1 : (atM1.envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
  have b2 : (atM1.envAt k (ghosts m0 vs) st.data).base 2 = gotAddr "free" := base_at (i := 1) hrs rfl
  have p0 : (Sym.ptr 1 0).eval (atM1.envAt k (ghosts m0 vs) st.data) = q := by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have sq := own_seen H P.kept hcm'
  have hseen : ∀ r ∈ [(q, 48), (gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [sq, got_seen H P.kept hsy]
  have hpw : [(q, 48), (gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_pair.mpr (by have := got_own P.kept hsy hcm'; unfold Apart at this ⊢; simp only at this ⊢; omega)
  have hlim : ∀ p ∈ [(0, 0, 8), (1, 0, 48)], (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b' n, (atM1.regions (ghosts m0 vs))[p.1]? = some (b', n) → p.2.2 ≤ n ∧ ∀ x, InRange b' n x → InRange q 48 x) := fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b' n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (q, 48) = some (b', n) from hb))
      exact ⟨le_rfl, fun _ h ↦ h⟩
  have val : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (atM1.envAt k (ghosts m0 vs) st.data) k st1 → ((List.range 6).all fun i ↦ hasWord atM1 lf.S 1 (8 * i) (.var (20 + i))) = true → EsAt st1.data.dmem q [low, high] := fun {lf st1} hl hw ↦ by
    refine esAt_of_words sq.noWrap fun e he m hm ↦ ?_
    have he : e < 2 := he
    have := leaf_word hl.1 (List.all_eq_true.mp hw (3 * e + m) (List.mem_range.mpr (by omega))) (show (atM1.regions (ghosts m0 vs))[1]? = some (q, 48) from rfl)
    rw [show 8 * (3 * e + m) = 24 * e + 8 * m by omega] at this
    interval_cases e <;> interval_cases m <;> exact this
  refine tmpl_walk H P.kept hp wM1 hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (bounds_ok H hrs (bs := [(1472, 16), (672, 16)]) (by decide)) ⟨trivial, rfl, trivial⟩ hs
    ⟨fun st1 hl hs1 ↦ ?_, fun st1 hl hs1 ↦ ?_, trivial⟩
  · simp only [atM1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hax.trans p0.symm
  · simp only [atM1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b2, BitVec.add_zero]; exact got_label P.kept hsy
    · exact frame_in H hrs (.of (a1 0 (by decide)) rfl)
    · exact frame_in H hrs (.of (a1 1 (by decide)) rfl)
    · exact frame_in H hrs (.of (a1 2 (by decide)) rfl)
    · exact frame_in H hrs (.of (a2 0 (by decide)) rfl)
    · exact frame_in H hrs (.of (a2 1 (by decide)) rfl)
    · exact frame_in H hrs (.of (a2 2 (by decide)) rfl)
    · exact frame_in H hrs (.ofNat hcap)
    · exact frame_in H hrs (.of hptr rfl)
  · rw [List.mem_singleton.mp hp']; exact b2
  · have hb : b.block 24 = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true (zero64 hN hl.2.1.1).symm)]
    obtain ⟨P1, f1, -⟩ := P.leaf H (psIn g m0) hrs hseen hpw hl (show wM1.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (show writesWithin wM1.S0 [(0, 0, 8), (1, 0, 48)] = true by decide +kernel)
      hcm hcn rfl hlim (by decide +kernel) (by decide +kernel)
    rw [hb, List.nil_append] at P1
    exact cont st1 σ' hl.2.2 P1 (FrSame.into (fun _ _ _ ↦ rfl) f1 rfl) (val hl (by decide +kernel)) ((tmpl_reg hl (show wM1.S0.reg .r15 = some (.ptr 1 0) by decide +kernel)).trans p0) hs1
  · have hb : b.block 24 = [(b.ptr, 24 * b.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false (zero64 hN hl.2.1.1).symm)]
    obtain ⟨P1, f1, -⟩ := P.leaf H (psIn g m0) hrs hseen hpw hl (show wM1.S1.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega) (show writesWithin wM1.S1 [(0, 0, 8), (1, 0, 48)] = true by decide +kernel)
      hcm hcn rfl hlim (by decide +kernel) (by decide +kernel)
    rw [hb, List.singleton_append] at P1
    have P2 := P1.perm (List.Perm.swap (q, 48) (b.ptr, 24 * b.cap) l2)
    have hsub : ∀ x ∈ hold, x ∈ l1 ++ ((q, 48) :: l2) := fun x hx ↦ (List.mem_append.mp (hhold x hx)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine P2.free_call H (psIn g m0) hfree hSr hl.2.2.1 (tmpl_reg hl (show wM1.S1.reg .rdi = some (.var 27) by decide +kernel)) (fun _ h ↦ h) hsub hop hs1 fun st2 σ2 hpc2 P3 f2 o2 r2 hs2 ↦ ?_
    refine cont st2 σ2 (hpc2.trans hl.2.2.2) P3 ((FrSame.into (L := []) (fun _ _ _ ↦ rfl) f1 rfl).into f2 rfl) (Ag.es (val hl (by decide +kernel)) (o2.ag (b := (q, 48)) (List.mem_append_right _ List.mem_cons_self) le_rfl))
      ((r2 .r15 rfl).trans ((tmpl_reg hl (show wM1.S1.reg .r15 = some (.ptr 1 0) by decide +kernel)).trans p0)) hs2

end

end ProverAsm.Bus.X64.Products.Children
