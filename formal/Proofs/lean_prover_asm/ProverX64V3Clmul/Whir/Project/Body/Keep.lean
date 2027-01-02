module

public import ProverX64V3Clmul.Whir.Project.Body.Nums

/-!
# The closure of `Terms::project`: facts about blocks, and a refused allocation

- `On`, `Facts`: facts each about the bytes of one block; `Facts.step`: a step that changes one block keeps the facts about the others. `Zf`: a block's elements are zero.
- `HAt.refused`: after a refused allocation the code runs to the exit that the call names. `HAt.alloc`: a call of `malloc`, and what goes on from the new block.
- `FillCode.start8`, `FillCode.start1`: the run of a fill from the cut before it. `zero_last`: the last element, which the code after a fill clears.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

@[expose] public section

/-- `Q` is a fact about the bytes of the block `c`. -/
def On (c : BitVec 64 × Nat) (Q : DataMem → Prop) : Prop := ∀ d d' : DataMem, (∀ q, InRange c.1 c.2 q → d'.get? q = d.get? q) → Q d → Q d'

/-- **Facts about blocks**, each about the bytes of its block. -/
structure Facts (new : List (BitVec 64 × Nat)) (l : List ((BitVec 64 × Nat) × (DataMem → Prop))) (d : DataMem) : Prop where
  on : ∀ p ∈ l, On p.1 p.2
  mem : ∀ p ∈ l, p.1 ∈ new
  h : ∀ p ∈ l, p.2 d

/-- The first `z` words of each of `N` elements of `s` bytes are zero. -/
def Zf (p : BitVec 64) (s z N : Nat) (d : DataMem) : Prop := ∀ j < N, ∀ w < z, W8 d (p + BitVec.ofNat 64 (s * j + 8 * w)) 0

end

public section

theorem On.zf {p : BitVec 64} {s z N : Nat} (hw : NoWrap p (s * N)) (hz : 8 * z ≤ s) : On (p, s * N) (Zf p s z N) := fun d d' hs h j hj w hw' ↦
  (h j hj w hw').same fun u hu ↦ by
    have : s * j + s ≤ s * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [shift_add]; exact hs _ (sub_range hw (by omega))

theorem On.w8 {p v : BitVec 64} {n : Nat} (hw : NoWrap p n) (hn : 8 ≤ n) : On (p, n) fun d ↦ W8 d p v := fun _ _ hs h ↦ h.same fun _ hu ↦ hs _ (sub_range hw (by omega))

section
variable [Host] {x : Fx} {new new' : List (BitVec 64 × Nat)} {l : List ((BitVec 64 × Nat) × (DataMem → Prop))} {d : MachineData} {d1 d2 : DataMem}

omit [Host] in
theorem Facts.nil {d : DataMem} : Facts new [] d := ⟨by simp, by simp, by simp⟩

omit [Host] in
theorem Facts.cons {d : DataMem} (h : Facts new l d) {c : BitVec 64 × Nat} {Q : DataMem → Prop} (hc : c ∈ new) (ho : On c Q) (hq : Q d) : Facts new ((c, Q) :: l) d :=
  ⟨fun p hp ↦ by rcases List.mem_cons.mp hp with rfl | hp; exacts [ho, h.on p hp], fun p hp ↦ by rcases List.mem_cons.mp hp with rfl | hp; exacts [hc, h.mem p hp],
    fun p hp ↦ by rcases List.mem_cons.mp hp with rfl | hp; exacts [hq, h.h p hp]⟩

/-- **A step that changes at most the block `c`** keeps the facts about the others. -/
theorem Facts.step (h : Facts new l d1) (hp : Hp x new d) {c : BitVec 64 × Nat} (hc : c ∈ new) (hn : ∀ p ∈ l, p.1 ≠ c)
    (hs : ∀ q, Live x new q → ¬ InRange c.1 c.2 q → d2.get? q = d1.get? q) : Facts new l d2 :=
  ⟨h.on, h.mem, fun p hp' ↦ h.on p hp' _ _ (fun q hq ↦ hs q (.inr (.inr ⟨p.1, h.mem p hp', hq⟩)) (hp.ne (h.mem p hp') hc (hn p hp') hq)) (h.h p hp')⟩

/-- A step that changes no block. -/
theorem Facts.keep (h : Facts new l d1) (hm : ∀ c ∈ new, c ∈ new') (hs : ∀ q, Live x new q → d2.get? q = d1.get? q) : Facts new' l d2 :=
  ⟨h.on, fun p hp ↦ hm _ (h.mem p hp), fun p hp' ↦ h.on p hp' _ _ (fun q hq ↦ hs q (.inr (.inr ⟨p.1, h.mem p hp', hq⟩))) (h.h p hp')⟩

end

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {A B : Cut2} {new new' : List (BitVec 64 × Nat)}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A cut without written regions. -/
theorem Tk.good0 (T : Tk x k kf ka kd y t o) {W : List Write} (hs : Walk.Shape { L0 with words := W } [] [] [] B) (ha : B.aliases = jobA)
    (h : ∀ g d, P g d → ∃ b, Gh y t o b g) : Good x k B new P := fun g d hP hp ↦ by
  obtain ⟨_, hg⟩ := h g d hP
  exact ⟨T.regs hg hs hp (by simp) (by simp) List.Pairwise.nil, ali_ok hg (al := []) (rest := []) (by rw [hs.rs]; rfl) ha (by simp)⟩

/-- **A refused allocation**: the code runs to the exit that the call names, by the place `i`. -/
theorem HAt.refused (T : Tk x k kf ka kd y t o) (h : HAt x k A new P g st) (hg : Gh y t o b g) (hi : A.i ∈ [104, 191, 217, 289, 299, 4033]) (h0 : reg st.data .rax = 0) (href : Host.refuses) {jt jt' : List (Nat × Nat)} {cuts cuts' : List Nat}
    {lv : List Leaf} (hrun : run ProjectClosure0.code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {W : List Write} {SN : SState} {r : Nat} (hs : Walk.Shape { L0 with words := W } [] [] [] B) (ha : B.aliases = jobA)
    (hN : run ProjectClosure0.code jt' cuts' B.i B.S = some [⟨[], SN, .call rawVecHandleErrorLabel r⟩]) (hr : B.ret = r) (h8 : SN.reg .rdi = some (.lit 8))
    (cont : AllOf (fun lf ↦ (edgeC 11984 [] A B lf.S = true ∧ lf.stop = .at B.i) ∨ ¬ CondsOk (A.envAt k g st.data) lf.conds) lv) :
    Eventually (x.c.tr (new ++ x.old)) x.c.stp st := by
  have hx := T.ok
  have hw := h.regs.within hx h.at2.fixed
  have run : Eventually (step1Acc (AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old)) (AllocWr x.c.S x.c.W x.c.mc (new ++ x.old)) Host.exe) VecExit st := by
    refine At2.walkR (fun _ _ h ↦ .single h) T.pc h.at2 hw hrun hret (ChunkWalk.allOf_of fun lf hlf st' hl ↦ ?_)
    rcases allOf_get cont lf hlf with ⟨he, hst⟩ | hn
    · obtain ⟨cs, S, sp⟩ := lf
      obtain rfl : sp = _ := hst
      have hB := h.to (σ := []) (P' := fun g _ ↦ Gh y t o b g) hx (T.good0 hs ha fun _ _ h ↦ ⟨b, h⟩) T.F hl he fun _ _ ↦ hg
      refine At2.walkR (fun _ _ h ↦ .single h) T.pc hB.at2 (hB.regs.within hx hB.at2.fixed) hN ⟨by rw [← hr]; rfl, trivial⟩ ⟨fun st2 hl2 ↦ .done _ ?_, trivial⟩
      exact ⟨hl2.2.2.1, by rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ h8]; exact (by decide : (BitVec.ofNat 64 8) ≠ 0), href⟩
    · exact absurd hl.2.1 hn
  have hsite : LibSite.c "malloc" (Host.addrOf (k + A.i)) VecExit ∈ projCalls k := List.mem_map_of_mem (f := fun i ↦ LibSite.c "malloc" (Host.addrOf (k + i)) VecExit) hi
  exact ((ClaimNull.of_run hsite h.at2.pc h0 href run).monoR fun _ h ↦ T.stp _ h).of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)

end

end

end ProverX64V3Clmul.Whir.Project.Body
