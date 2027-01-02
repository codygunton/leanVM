module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Children.Point
import all ProverAsm.Bus.X64.Products.Children.Point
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
# The next point's `Vec` (3015 to 3031, and 8643 to 8662)

- `PointDone`: the next point's `Vec`. `new_head`: its header, with the two challenges.
- `extend`: room for the rounds' challenges, and their copy. `drop_rs`: the `free` of their buffer.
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

/-- **The next point is complete**: its `Vec` is at 488, with the challenges `z`; the rounds' buffer is freed. -/
structure PointDone (m0 : MachineData) (b : Buf) (z : List E) (m : MachineData) : Prop where
  head : b.At m.dmem (gf m0 488) z.length
  some : 2 ≤ b.cap
  es : EsAt m.dmem b.ptr z
  r12 : reg m .r12 = BitVec.ofNat 64 z.length
  r15 : reg m .r15 = b.ptr


end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {Q : MachineState → Prop} {hold l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

variable {hold' : List (BitVec 64 × Nat)}

variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
include H hp

omit [Host] H hp in
theorem PointDone.keep {m m' : MachineData} {b : Buf} {z : List E} (h : PointDone m0 b z m) (hf : FrSame m0 [] m.dmem m'.dmem) (ho : OwnSame (b.block 24) m.dmem m'.dmem) (hr : reg m' .r12 = reg m .r12) (hr' : reg m' .r15 = reg m .r15) : PointDone m0 b z m' :=
  ⟨h.head.keep (hf.ag rfl (by decide)), h.some, Ag.es h.es (Buf.ag ho (fun _ h ↦ h) h.head.le), hr.trans h.r12, hr'.trans h.r15⟩

/-- **The rounds' buffer is freed, if it has a block** (3028 to 3031). -/
theorem drop_rs (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {b r : Buf} {z : List E} (P : Path' pointL hold h0 lines (depth m0) l1 (b.block 24 ++ (r.block 24 ++ l2)) σ' pv sp bytes st.data)
    (D : PointDone m0 b z st.data) (hhold : ∀ x ∈ hold', x ∈ hold) (hhold' : ∀ x ∈ hold', x ∈ l1 ++ l2) (hpc : r.cap = 0 ∧ st.pc = Host.addrOf (k + 3031) ∨ r.cap ≠ 0 ∧ st.pc = Host.addrOf (k + 3028) ∧ reg st.data .rbx = r.ptr)
    (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + 3031) → Path' pointL hold' h0 lines (depth m0) l1 (b.block 24 ++ l2) σ'' pv sp bytes st'.data → PointDone m0 b z st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  rcases hpc with ⟨hc, hpc⟩ | ⟨hc, hpc, hbx⟩
  · rw [show r.block 24 = [] from by rw [Buf.block, ite_eq_left hc], List.nil_append] at P
    exact cont st σ' hpc (P.less hhold) D (fun _ _ _ ↦ rfl) hs
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hb : r.block 24 = [(r.ptr, 24 * r.cap)] := by rw [Buf.block, ite_eq_right hc]
  have hrs : atR.regions (ghosts m0 [gotAddr "free", 0, 0, 0, r.ptr]) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  refine P.run H (psIn g m0) hp wR hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ hs ⟨⟨0, [], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [atR, gotCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hbx
  · rw [List.mem_singleton.mp hw', base_at (i := 0) hrs rfl, BitVec.add_zero]
    exact got_label P.kept hsy
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  have D1 := D.keep f1 (fun c hc q hq ↦ s1 q (P.kept.own_stk H (List.mem_append_right _ (List.mem_append_left _ hc)) hq)) (tmpl_reg hl (show wR.S0.reg .r12 = some (.reg .r12) by decide +kernel)) (tmpl_reg hl (show wR.S0.reg .r15 = some (.reg .r15) by decide +kernel))
  have hperm : ((r.ptr, 24 * r.cap) :: (b.block 24 ++ l2)).Perm (b.block 24 ++ (r.block 24 ++ l2)) := by rw [hb, List.singleton_append]; exact List.perm_middle.symm
  refine (P1.perm hperm).free_call H (psIn g m0) hfree hSr hl.2.2.1 (tmpl_reg hl (show wR.S0.reg .rdi = some (.var 22) by decide +kernel)) hhold
    (fun x hx ↦ (List.mem_append.mp (hhold' x hx)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)) hop hs1 fun st2 σ2 hpc2 P2 f2 o2 r2 hs2 ↦ ?_
  exact cont st2 σ2 (hpc2.trans hl.2.2.2) P2 (D1.keep f2 (o2.sub fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (r2 .r12 rfl) (r2 .r15 rfl)) (f1.into f2 rfl) hs2

omit [Host] H hp in
theorem lea3 {n : Nat} (p : BitVec 64) : BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = p + BitVec.ofNat 64 (24 * n) := by
  simp only [add64, mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

/-- **The rounds' challenges go after the two** (8643 to 3028 or 3031). -/
theorem extend (hres : ReserveStopFor AllocAbort coreReserveSym 24 8 rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {q : BitVec 64} {r : Buf} {low high : E} {rs : List E}
    (P : Path' pointL (l1 ++ (r.block 24 ++ l2)) h0 lines (depth m0) l1 ((Buf.mk q 2).block 24 ++ (r.block 24 ++ l2)) σ' pv sp bytes st.data) (D : PointDone m0 ⟨q, 2⟩ [low, high] st.data) (hR : r.At h0.dmem (gf m0 2184) rs.length)
    (hrs0 : EsAt h0.dmem r.ptr rs) (h0r : 0 < rs.length) (hsm : rs.length < 2 ^ 20) (hbx : reg st.data .rbx = r.ptr) (h14 : reg st.data .r14 = BitVec.ofNat 64 rs.length) (hpc : st.pc = Host.addrOf (k + 8643)) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' b, (r.cap = 0 ∧ st'.pc = Host.addrOf (k + 3031) ∨ r.cap ≠ 0 ∧ st'.pc = Host.addrOf (k + 3028) ∧ reg st'.data .rbx = r.ptr) →
      Path' pointL (l1 ++ (r.block 24 ++ l2)) h0 lines (depth m0) l1 (b.block 24 ++ (r.block 24 ++ l2)) σ'' pv sp bytes st'.data → PointDone m0 b (low :: high :: rs) st'.data → FrSame m0 [(488, 512)] st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hrc := hR.le
  have hrp : 0 < r.cap := by omega
  have hrb : r.block 24 = [(r.ptr, 24 * r.cap)] := by rw [Buf.block, ite_eq_right (by omega)]
  have hsy : "memcpy" ∈ runtimeSyms := by decide +kernel
  have hrl : rs.length < 2 ^ 64 := by omega
  have rin : ∀ {l : List (BitVec 64 × Nat)}, (r.ptr, 24 * r.cap) ∈ l1 ++ pv.block 1 ++ (l ++ (r.block 24 ++ l2)) := fun {l} ↦ by rw [hrb]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have rhold : ∀ x ∈ r.block 24, x ∈ l1 ++ (r.block 24 ++ l2) := fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)
  -- the room
  have hg1 : atV.regions (ghosts m0 [0, 0, 0, 0, 0, BitVec.ofNat 64 rs.length]) = frameReg m0 :: [] := rfl
  refine P.run H (psIn g m0) hp wV hg1 (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ hs ⟨⟨0, [], depth m0 + 8, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [atV, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hg1 0).symm
    · exact h14
  have D1 : PointDone m0 ⟨q, 2⟩ [low, high] st1.data := ⟨D.head.keep (f1.ag rfl (by decide)), D.some, Ag.es D.es (fun i hi ↦ s1 _ (P.kept.own_stk H (b := (q, 48)) (List.mem_append_right _ (List.mem_append_left _ (.head _))) (inRange_lt' hi))),
    (tmpl_reg hl (show wV.S0.reg .r12 = some (.reg .r12) by decide +kernel)).trans D.r12,
    (tmpl_reg hl (show wV.S0.reg .r15 = some (.reg .r15) by decide +kernel)).trans D.r15⟩
  have hw := Roots.at_words (o := 488) D1.head
  have hperm : ∀ b : Buf, (b.block 24 ++ (l1 ++ pv.block 1 ++ (r.block 24 ++ l2))).Perm (l1 ++ pv.block 1 ++ (b.block 24 ++ (r.block 24 ++ l2))) := fun b ↦ List.perm_append_comm_assoc _ _ _
  refine vec_step H (by decide) hres hSr (b := ⟨q, 2⟩) (len := 2) (n := rs.length) (o := 488) (P1.kept.perm (hperm _)) hw.1 hw.2.1 (by decide) le_rfl (Nat.le_add_right _ _) (by omega) hl.2.2.1
    ((tmpl_reg hl (show wV.S0.reg .rdi = some (.ptr 0 496) by decide +kernel)).trans (frame_ptr H hg1 488)) (by rw [tmpl_reg hl (show wV.S0.reg .rsi = some (.lit 2) by decide +kernel)]; rfl)
    (by rw [tmpl_reg hl (show wV.S0.reg .rdx = some (.var 23) by decide +kernel)]; exact ofNat_word hrl) (by rw [tmpl_reg hl (show wV.S0.reg .rcx = some (.lit 8) by decide +kernel)]; rfl)
    (by rw [tmpl_reg hl (show wV.S0.reg .r8 = some (.lit 24) by decide +kernel)]; rfl) hs1 stop fun st2 σ2 b k2 ha hcap hcs hal c1 c2 hby ↦ ?_
  have pin : ∀ x ∈ pv.block 1, x ∈ l1 ++ pv.block 1 ++ (r.block 24 ++ l2) := fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
  have k2' := k2.perm (hperm b).symm
  have T2 := tr_after H (psIn g m0) hop P1.tr k2' ha fun x hx ↦ ⟨(hperm b).mem_iff.mp (List.mem_append_right _ (pin x hx)), pin x hx⟩
  have mid : ∀ x ∈ l1 ++ (r.block 24 ++ l2), x ∈ l1 ++ pv.block 1 ++ (r.block 24 ++ l2) := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have P2 : Path' pointL (l1 ++ (r.block 24 ++ l2)) h0 lines (depth m0) l1 (b.block 24 ++ (r.block 24 ++ l2)) σ2 pv sp bytes st2.data := P1.after k2' ha rfl (fun _ h ↦ h) mid
    (fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)) T2
  have hbp : 0 < b.cap := by omega
  have hbb : b.block 24 = [(b.ptr, 24 * b.cap)] := by rw [Buf.block, ite_eq_right (by omega)]
  have bin : (b.ptr, 24 * b.cap) ∈ l1 ++ pv.block 1 ++ (b.block 24 ++ (r.block 24 ++ l2)) := by rw [hbb]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  have lb := own_live P2.kept bin
  have w2 : FW m0 st2.data 504 2 := ha.frame.word rfl (by decide) hw.2.2
  have hes2 : EsAt st2.data.dmem b.ptr [low, high] := es_copy D1.es (by have := lb.2.1; unfold NoWrap at this ⊢; simp only [List.length_cons, List.length_nil] at this ⊢; omega) hby
  have hpc2 := ha.pc.trans hl.2.2.2
  have bx2 : reg st2.data .rbx = r.ptr := ((ha.regs .rbx rfl).trans (tmpl_reg hl (show wV.S0.reg .rbx = some (.reg .rbx) by decide +kernel))).trans hbx
  have r142 : reg st2.data .r14 = BitVec.ofNat 64 rs.length := (ha.regs .r14 rfl).trans (tmpl_reg hl (show wV.S0.reg .r14 = some (.var 23) by decide +kernel))
  -- the copy
  have hg2 : atV1.regions (ghosts m0 [gotAddr "memcpy", 0, b.ptr, BitVec.ofNat 64 2, r.ptr, BitVec.ofNat 64 rs.length]) = frameReg m0 :: [(gotAddr "memcpy", 8)] := rfl
  refine P2.run H (psIn g m0) hp wV1 hg2 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P2.kept hsy) (List.pairwise_singleton _ _) hpc2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ ha.reach ⟨⟨0, [], depth m0 + 8, by decide +kernel, by omega, fun st3 hl3 hs3 P3 f3 s3 ↦ ?_⟩, trivial⟩
  · simp only [atV1, gotCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (P2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hg2 0).symm
    · exact bx2
    · exact r142
  · simp only [atV1, gotCut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [base_at (i := 0) hg2 rfl, BitVec.add_zero]; exact got_label P2.kept hsy
    · exact frame_in H hg2 (.of c2 rfl)
    · exact frame_in H hg2 (.ofNat w2)
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hg2 rfl
  have hnd := own_nodup P3.kept
  have hne : (b.ptr, 24 * b.cap) ≠ (r.ptr, 24 * r.cap) := fun e ↦ by
    have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2
    exact h1 _ (by rw [hbb]; exact List.mem_singleton_self _) _ (List.mem_append_left _ (by rw [hrb]; exact List.mem_singleton_self _)) e
  have hn24 : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * rs.length) := by
    simp only [add64, mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 1
    omega
  refine copy_step H hcpy hSr P3.kept bin rin hne (o := 48) (n := 24 * rs.length) (by omega) (by simp only; omega) (by simp only; omega) hl3.2.2.1
    ((tmpl_reg hl3 (show wV1.S0.reg .rdi = some (.bin .add .W64 (.var 20) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 8))) by decide +kernel)).trans (lea3 (n := 2) b.ptr))
    (tmpl_reg hl3 (show wV1.S0.reg .rsi = some (.var 22) by decide +kernel))
    (by rw [tmpl_reg hl3 (show wV1.S0.reg .rdx = some (.bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 2))) by decide +kernel)]; exact (congrArg BitVec.toNat hn24).trans (ofNat_word (by omega)))
    hs3 fun st4 k4 ha4 hby4 hold4 ↦ ?_
  have hb2 : (b.ptr, 24 * b.cap) ∉ l1 ++ pv.block 1 ++ (r.block 24 ++ l2) := (List.nodup_cons.mp ((show (l1 ++ pv.block 1 ++ (b.block 24 ++ (r.block 24 ++ l2))).Perm ((b.ptr, 24 * b.cap) :: (l1 ++ pv.block 1 ++ (r.block 24 ++ l2))) by
    rw [hbb, List.singleton_append]; exact List.perm_middle).nodup_iff.mp hnd)).1
  have keep4 : ∀ x ∈ l1 ++ pv.block 1 ++ (r.block 24 ++ l2), x ∈ (l1 ++ pv.block 1 ++ (b.block 24 ++ (r.block 24 ++ l2))).filter (· ∉ [(b.ptr, 24 * b.cap)]) := fun x hx ↦
    List.mem_filter.mpr ⟨(hperm b).mem_iff.mp (List.mem_append_right _ hx), decide_eq_true fun h ↦ hb2 (List.mem_singleton.mp h ▸ hx)⟩
  have T4 := tr_after H (psIn g m0) hop P3.tr k4 ha4 fun x hx ↦ ⟨(hperm b).mem_iff.mp (List.mem_append_right _ (pin x hx)), keep4 x (pin x hx)⟩
  have P4 : Path' pointL (l1 ++ (r.block 24 ++ l2)) h0 lines (depth m0) l1 (b.block 24 ++ (r.block 24 ++ l2)) σ2 pv sp bytes st4.data := P3.after k4 ha4 rfl (fun _ h ↦ h) (fun x hx ↦ keep4 x (mid x hx)) P3.sub T4
  have hes4 : EsAt st4.data.dmem b.ptr (low :: high :: rs) := by
    have nb := lb.2.1
    have b48 : (b.ptr + BitVec.ofNat 64 (24 * [low, high].length)).toNat = b.ptr.toNat + 48 := toNat_add_ofNat _ _ (by have := lb.2.2.2.2.2; simp only at this; show b.ptr.toNat + 48 < 2 ^ 64; omega)
    have hr3 : EsAt st3.data.dmem r.ptr rs := Ag.es hrs0 (Buf.ag P3.own rhold hrc)
    refine es_append (xs := [low, high]) (ys := rs) (Ag.es hes2 fun i hi ↦ ?_) (es_copy hr3 (by unfold NoWrap at nb ⊢; simp only at nb ⊢; rw [b48]; omega) hby4) (by unfold NoWrap at nb ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at nb ⊢; omega)
    have hi : i < 48 := hi
    exact (hold4 i hi).trans (s3 _ (P2.kept.own_stk H bin (inRange_lt' (by simp only; omega))))
  have w2' : FW m0 st4.data 504 2 := (f3.into ha4.frame rfl).word rfl (by decide) w2
  have hrw := Roots.at_words (o := 2184) (hR.keep (P4.frame.ag rfl (by decide)))
  have hrcap : r.cap < 2 ^ 64 := hR.cap.1
  have hg3 : atV2.regions (ghosts m0 [0, 0, 0, BitVec.ofNat 64 2, 0, BitVec.ofNat 64 rs.length, BitVec.ofNat 64 r.cap]) = frameReg m0 :: [] := rfl
  have bx4 : reg st4.data .rbx = r.ptr := (ha4.regs .rbx rfl).trans (tmpl_reg hl3 (show wV1.S0.reg .rbx = some (.var 22) by decide +kernel))
  have c4 : FW m0 st4.data 488 b.cap ∧ FW m0 st4.data 496 b.ptr.toNat := ⟨(f3.into ha4.frame rfl).word rfl (by decide) c1, (f3.into ha4.frame rfl).word rfl (by decide) c2⟩
  have fin : ∀ {cs : List (SBool × Bool)} {stp : Stop} {st5 : MachineState}, (⟨cs, wV2.S0, stp⟩ : Leaf).Holds (atV2.envAt k (ghosts m0 [0, 0, 0, BitVec.ofNat 64 2, 0, BitVec.ofNat 64 rs.length, BitVec.ofNat 64 r.cap]) st4.data) k st5 →
      FrSame m0 [(504, 512)] st4.data.dmem st5.data.dmem → (∀ q, ¬ scratchRet m0 S q → st5.data.dmem.get? q = st4.data.dmem.get? q) → PointDone m0 b (low :: high :: rs) st5.data := fun {cs stp st5} hl5 f5 s5 ↦ by
    have hs3 : BinOp.add.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (rs.length + 2) := by rw [add64, ← BitVec.ofNat_add]
    have w := tmpl_word H hg3 hl5 (o := 504) (v := .bin .add .W64 (.var 23) (.var 21)) (show hasWord atV2 wV2.S0 0 (504 + 8) _ = true by decide +kernel)
    have w : FW m0 st5.data 504 (rs.length + 2) := by
      have e := (congrArg BitVec.toNat hs3).trans (ofNat_word (by omega))
      exact e ▸ w
    refine ⟨⟨ProverAsm.Bus.X64.usizeAt_of_wordAt (f5.word rfl (by decide) c4.1) (by omega), ?_, ?_, by simp only [List.length_cons]; omega, by omega, fun e ↦ lb.2.2.1 e, hal⟩, by omega,
      Ag.es hes4 fun i hi ↦ s5 _ (P4.kept.own_stk H bin (inRange_lt' (by simp only [List.length_cons] at hi; omega))), (tmpl_reg hl5 (show wV2.S0.reg .r12 = some (.bin .add .W64 (.var 23) (.var 21)) by decide +kernel)).trans hs3,
      (tmpl_reg hl5 (show wV2.S0.reg .r15 = some (.reg .r15) by decide +kernel)).trans ((ha4.regs .r15 rfl).trans (tmpl_reg hl3 (show wV1.S0.reg .r15 = some (.var 20) by decide +kernel)))⟩
    · have := ProverAsm.Bus.X64.usizeAt_of_wordAt (f5.word (o := 496) rfl (by decide) c4.2) b.ptr.isLt
      rwa [show (496 : Nat) = 488 + 8 from rfl, gf_add] at this
    · have := ProverAsm.Bus.X64.usizeAt_of_wordAt w (by omega)
      rwa [show (504 : Nat) = 488 + 16 from rfl, gf_add] at this
  have F : FrSame m0 [(488, 512)] st.data.dmem st4.data.dmem := ((FrSame.into (fun _ _ _ ↦ rfl) f1 rfl).into ha.frame rfl).into (f3.into ha4.frame rfl) rfl
  refine P4.run H (psIn g m0) hp wV2 hg3 (fun _ h ↦ by cases h) .nil (ha4.pc.trans hl3.2.2.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ ha4.reach ⟨⟨8, [(504, 512)], depth m0, by decide +kernel, by omega, fun st5 hl5 hs5 P5 f5 s5 ↦ ?_⟩,
      ⟨8, [(504, 512)], depth m0, by decide +kernel, by omega, fun st5 hl5 hs5 P5 f5 s5 ↦ ?_⟩, trivial⟩
  · simp only [atV2, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (P4.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hg3 0).symm
    · exact (ha4.regs .r14 rfl).trans (tmpl_reg hl3 (show wV1.S0.reg .r14 = some (.var 23) by decide +kernel))
    · exact (ha4.regs .r12 rfl).trans (tmpl_reg hl3 (show wV1.S0.reg .r12 = some (.var 21) by decide +kernel))
  · rw [List.mem_singleton.mp hw']
    exact frame_in H hg3 (.ofNat hrw.1)
  · exact cont st5 σ2 b (.inr ⟨by omega, hl5.2.2, (tmpl_reg hl5 (show wV2.S0.reg .rbx = some (.reg .rbx) by decide +kernel)).trans bx4⟩) P5 (fin hl5 f5 s5) (F.into f5 rfl) hs5
  · have e : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 r.cap) (BitVec.ofNat 64 0)) = false := hl5.2.1.1
    have := zero64 hrcap (t := true) (by simpa using e)
    exact absurd (of_decide_eq_true this.symm) (by omega)

/-- **The next point's header** (3015), with the two challenges: the code goes on to the rounds' challenges, or to the `free` of their buffer where there are none. -/
theorem new_head {q : BitVec 64} {r : Buf} {low high : E} {rs : List E} (P : Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: l2) σ' pv sp bytes st.data) (hq0 : q ≠ 0) (hq8 : q.toNat % 8 = 0)
    (hes : EsAt st.data.dmem q [low, high]) (h15 : reg st.data .r15 = q) (hR : r.At h0.dmem (gf m0 2184) rs.length) (hsm : rs.length < 2 ^ 20) (hpc : st.pc = Host.addrOf (k + 3015)) (hs : Reaches s0 st)
    (more : ∀ st', 0 < rs.length → st'.pc = Host.addrOf (k + 8643) → reg st'.data .rbx = r.ptr → reg st'.data .r14 = BitVec.ofNat 64 rs.length → Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: l2) σ' pv sp bytes st'.data →
      PointDone m0 ⟨q, 2⟩ [low, high] st'.data → FrSame m0 [(488, 512)] st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st')
    (none : ∀ st', rs.length = 0 → (r.cap = 0 ∧ st'.pc = Host.addrOf (k + 3031) ∨ r.cap ≠ 0 ∧ st'.pc = Host.addrOf (k + 3028) ∧ reg st'.data .rbx = r.ptr) → Path' pointL hold h0 lines (depth m0) l1 ((q, 48) :: l2) σ' pv sp bytes st'.data →
      PointDone m0 ⟨q, 2⟩ [low, high] st'.data → FrSame m0 [(488, 512)] st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hw := Roots.at_words (o := 2184) (hR.keep (P.frame.ag rfl (by decide)))
  have hrl : rs.length < 2 ^ 64 := by omega
  have hrs : atN.regions (ghosts m0 [0, 0, q, BitVec.ofNat 64 r.cap, r.ptr, BitVec.ofNat 64 rs.length]) = frameReg m0 :: [] := rfl
  have c23 : ∀ {t : Bool}, (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 rs.length)) (BitVec.ofNat 64 0)) = t → (rs.length = 0 ↔ t = false) := fun {t} e ↦ by
    rw [and_self64] at e
    have := zero64 hrl (t := !t) (by rw [← e, Bool.not_not])
    constructor
    · intro h; rw [h] at this; simpa using this
    · intro h; rw [h] at this; exact of_decide_eq_true this.symm
  have done : ∀ {cs : List (SBool × Bool)} {stp : Stop} {Sy : SState} {st1 : MachineState} {w : Sym}, (⟨cs, Sy, stp⟩ : Leaf).Holds (atN.envAt k (ghosts m0 [0, 0, q, BitVec.ofNat 64 r.cap, r.ptr, BitVec.ofNat 64 rs.length]) st.data) k st1 →
      (hasWord atN Sy 0 496 (.lit 2) && hasWord atN Sy 0 504 (.var 20) && hasWord atN Sy 0 512 w && decide (Sy.reg .r12 = some w) && decide (Sy.reg .r15 = some (.var 20))) = true →
      w.eval (atN.envAt k (ghosts m0 [0, 0, q, BitVec.ofNat 64 r.cap, r.ptr, BitVec.ofNat 64 rs.length]) st.data) = BitVec.ofNat 64 2 → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) → PointDone m0 ⟨q, 2⟩ [low, high] st1.data :=
    fun {cs stp Sy st1 w} hl hk he s1 ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
      have w1 := tmpl_word H hrs hl (o := 488) k1
      have w2 := tmpl_word H hrs hl (o := 496) k2
      have w3 := tmpl_word H hrs hl (o := 504) k3
      rw [he] at w3
      rw [show (496 : Nat) = 488 + 8 from rfl, gf_add] at w2
      rw [show (504 : Nat) = 488 + 16 from rfl, gf_add] at w3
      exact ⟨⟨ProverAsm.Bus.X64.usizeAt_of_wordAt w1 (show 2 < 2 ^ 64 by decide), ProverAsm.Bus.X64.usizeAt_of_wordAt w2 q.isLt, ProverAsm.Bus.X64.usizeAt_of_wordAt w3 (show 2 < 2 ^ 64 by decide), le_rfl, show 2 < 2 ^ 63 by decide, hq0, hq8⟩, le_rfl,
        Ag.es hes fun i hi ↦ s1 _ (P.kept.own_stk H (b := (q, 48)) (List.mem_append_right _ List.mem_cons_self) (inRange_lt' hi)), (tmpl_reg hl k4).trans he, tmpl_reg hl k5⟩
  have a2 : rs.length = 0 → BinOp.add.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 2) = BitVec.ofNat 64 2 := fun h ↦ by rw [h]; decide
  refine P.run H (psIn g m0) hp wN hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial, trivial⟩ hs
    ⟨⟨8, [(488, 512)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, ⟨8, [(488, 512)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩,
      ⟨8, [(488, 512)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [atN, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h15
  · simp only [atN, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    exacts [frame_in H hrs (.ofNat hw.1), frame_in H hrs (.of hw.2.1 rfl), frame_in H hrs (.ofNat hw.2.2)]
  · refine more st1 (Nat.pos_of_ne_zero fun h ↦ by have := (c23 hl.2.1.1).mp h; cases this) hl.2.2 (tmpl_reg hl (show wN.S0.reg .rbx = some (.var 22) by decide +kernel)) (tmpl_reg hl (show wN.S0.reg .r14 = some (.var 23) by decide +kernel)) P1
      (done hl (w := .lit 2) (by decide +kernel) rfl s1) f1 hs1
  · have h0 := (c23 hl.2.1.2.1).mpr rfl
    exact none st1 h0 (.inl ⟨of_decide_eq_true (zero64 hR.cap.1 hl.2.1.1).symm, hl.2.2⟩) P1 (done hl (w := .bin .add .W64 (.var 23) (.lit 2)) (by decide +kernel) (a2 h0) s1) f1 hs1
  · have h0 := (c23 hl.2.1.2.1).mpr rfl
    exact none st1 h0 (.inr ⟨of_decide_eq_false (zero64 hR.cap.1 hl.2.1.1).symm, hl.2.2, tmpl_reg hl (show wN.S1.reg .rbx = some (.var 22) by decide +kernel)⟩) P1 (done hl (w := .bin .add .W64 (.var 23) (.lit 2)) (by decide +kernel) (a2 h0) s1) f1 hs1

end

end ProverAsm.Bus.X64.Products.Children
