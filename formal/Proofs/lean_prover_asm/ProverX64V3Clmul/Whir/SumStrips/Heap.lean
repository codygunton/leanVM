module

public import ProverX64V3Clmul.Whir.SumStrips.Zero
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# The sparse transform's second pass: the calls of the allocator

- `afterCall`: a cut after a call of the allocator, from new memory. `heapAt'`: the state at the call.
- `mallocGo`, `freeGo`: a walk to a call of `malloc` or of `free`, then the rest of the claim. `nullStop`: a refused allocation ends at `handle_error`.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult add64 sub64 mul64 and64)
open ProverX64V3Clmul.Whir.RunReplica (reg_sub noOwn at_of)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {g : Nat → BitVec 64} {st st1 st' : MachineState} {A' B : Cut2} {P M : (Nat → BitVec 64) → DataMem → Prop}

/-- **At a call of the allocator.** -/
theorem heapAt' (hcl : Clm A D c m S) (hok : Ok L.F (CX A D c m S bs d)) (hA : AT A D c m S k bs d A' P g st) {SS : SState} (hm : Match (A'.envAt k g st.data) SS st1.data)
    (r1 : rspOf st1.data = g 17) (hS : 368 + rt.budget ≤ S) : HeapCall rt S rt.budget m st1 := by
  obtain ⟨h1, h2⟩ := callStk hok hA hm r1 hS
  refine ⟨Nat.le_refl _, h1, h2, ?_, hm.df.trans hA.p.df⟩
  have hb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  have := hcl.h16
  rw [r1]; omega

/-- **A cut after a call of the allocator**, which held the blocks `bs1`, from the memory that other claims leave. -/
theorem afterCall (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A') (hsB : Shape L [] [] B) {SS : SState}
    (hm : Match (A'.envAt k g st.data) SS st1.data) {res : List (Reg64 × Nat)} (hco : callOk L res A' B SS = true) (hr1 : rspOf st1.data = g 17)
    (hret : retOf st1.data = Host.addrOf (k + B.i)) (hS : 368 + rt.budget ≤ S) {bs1 bs' : List (BitVec 64 × Nat)}
    (hb : CallBack S rt.budget (RS A D c ids tb) (sumW A D c) m bs1 (fun _ ↦ False) st1 st') (hsub : bs1.Sublist bs)
    (hbs : bs' = bs1 ∨ ∃ b, NewBlock S (RS A D c ids tb) (sumW A D c) m bs1 st'.data.dmem b.1 b.2 ∧ bs' = b :: bs1) (hbo : baseOk L B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hM : (∀ q, sumW A D c q → st'.data.dmem.get? q = st.data.dmem.get? q) → M (gC [] res [] (A'.envAt k g st.data) st'.data) st'.data.dmem) :
    Sg A D c m S bs' st'.data.dmem ∧ AT A D c m S k bs' st'.data.dmem B M (gC [] res [] (A'.envAt k g st.data) st'.data) st' := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨-, hsc⟩ := callStk hok hA hm hr1 hS
  have hfb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  have scr : ∀ q, scratch st1.data rt.budget q → scratchRet m S q := fun q hq ↦ hsc q (LibcWitness.scratch_scratchRet hq)
  -- the return, with the memory at the call
  have h1 := callL (M := fun _ d' ↦ (∀ q, ¬ scratch m S q → ¬ Ownb A D c bs q → d'.get? q = st.data.dmem.get? q) ∧
      ∀ q, sumW A D c q → d'.get? q = st.data.dmem.get? q) (st2 := ⟨{ st'.data with dmem := st1.data.dmem }, st'.pc⟩) hok hC hA hsA hsB (by simp) hm hco (hb.pc.trans hret) hb.rsp hb.df
    hb.regs (Kept.refl _) (fun q _ _ ↦ rfl) hal hbd fun h ↦ ⟨h, fun q hq ↦ ?_⟩
  swap
  · have hlim : writesWithin SS [(0, 0, L.F)] = true := by
      have h := hco
      simp only [FnWalk.callOk, callOk2, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.2
    exact hm.sameOutside_within hA.wf hlim q fun hl ↦ (hcl.fix_stk (LibcWitness.scratch_scratchRet (hok.limF hsA hA.fixed hl))).2 hq
  have hg : gC [] res [] (A'.envAt k g st.data) { st'.data with dmem := st1.data.dmem } = gC [] res [] (A'.envAt k g st.data) st'.data := by
    funext j; unfold gC; cases res.find? (fun q ↦ q.2 == j) <;> rfl
  rw [hg] at h1
  have hP := h1.p
  have hsW : ∀ q, sumW A D c q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hb.mem q (.inr (.inl hq)) (fun hs ↦ (hcl.fix_stk (scr q hs)).2 hq) id
  have hsF : ∀ q, Fixs A D q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hb.mem q (sub_rd (d := d) (.inl hq)) (fun hs ↦ (hcl.fix_stk (scr q hs)).1 hq) id
  have blkR : ∀ b ∈ bs1, ∀ q, InRange b.1 b.2 q → AllocRd S (RS A D c ids tb) (sumW A D c) m bs1 q := fun b hb q hq ↦ .inr (.inr (.inr (.inr ⟨b, hb, hq⟩)))
  have old : ∀ b ∈ bs1, NoWrap b.1 b.2 ∧ (∀ q, InRange b.1 b.2 q → (st'.data.dmem.get? q).isSome ∧ ¬ Fixs A D q ∧ ¬ sumW A D c q ∧ ¬ scratchRet m S q) := fun b hb1 ↦ by
    obtain ⟨n1, n2⟩ := hsg.blk b (hsub.subset hb1)
    exact ⟨n1, fun q hq ↦ ⟨hb.mapped q (blkR b hb1 q hq) (hP.map q (.inr ⟨b, hsub.subset hb1, hq⟩)), (n2 q hq).2⟩⟩
  have base : Sg A D c m S bs1 st'.data.dmem :=
    ⟨fun q hq ↦ (hsF q hq).trans ((hP.fix q hq).trans (hsg.fix q hq)), fun q hq ↦ hb.mapped q (.inr (.inr (.inl hq))) (h1.kept q (hsg.stk q hq)),
      fun q hq ↦ hb.mapped q (.inr (.inl hq)) (hP.map q (.inl hq)), old, fun b hb ↦ hsg.pos b (hsub.subset hb), hsg.apart.sublist hsub⟩
  have hsg' : Sg A D c m S bs' st'.data.dmem := by
    rcases hbs with rfl | ⟨b, hn, rfl⟩
    · exact base
    refine ⟨base.fix, base.stk, base.out, fun b' hb' ↦ ?_, fun b' hb' ↦ ?_, List.pairwise_cons.2 ⟨fun b' hb' ↦ ?_, base.apart⟩⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · refine ⟨hn.noWrap, fun q hq ↦ ⟨?_, fun h ↦ hn.off q hq (sub_rd (d := d) (.inl h)), fun h ↦ hn.off q hq (.inr (.inl h)), fun h ↦ hn.off q hq (.inr (.inr (.inl h)))⟩⟩
        obtain ⟨i, hi, rfl⟩ := byteOfRange hn.noWrap hq
        exact hn.mapped i hi
      · exact base.blk b' hb'
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hn.pos
      · exact base.pos b' hb'
    · refine ChunkWalk.apart_of hn.pos (base.pos b' hb') fun i hi j hj e ↦ hn.off (b.1 + BitVec.ofNat 64 i) ?_ (blkR b' hb' _ ?_)
      · rw [inRange_iff hn.noWrap, toNat_off hn.noWrap hi]; omega
      · have hN := (old b' hb').1
        rw [e, inRange_iff hN, toNat_off hN hj]; omega
  refine ⟨hsg', ?_⟩
  have hlab : ∀ p ∈ B.labels, (B.envAt k (gC [] res [] (A'.envAt k g st.data) st'.data) { st'.data with dmem := st1.data.dmem }).base p.2 = (Kraken.Labels.label! p.1).toBitVec :=
    fun ⟨l, r⟩ hp ↦ h1.m.labels l r (hln _ hp)
  have g17 : gC [] res [] (A'.envAt k g st.data) st'.data 17 = g 17 :=
    (BitVec.add_left_inj _).1 (h1.fixed.base.trans hA.fixed.base.symm)
  refine rebase (x := CX A D c m S bs d) (x' := CX A D c m S bs' st'.data.dmem) (hcl.ok hsg' hcl.mapped) (conOk hcl) h1 hsB hbo hlab rfl (fun i hi h8 ↦ ?_)
    (fun q hq ↦ hsF q hq) (hM fun q hq ↦ (hsW q hq).trans (hP.p.2 q hq))
  have hfr := hok.frameB hA.fixed hi
  rw [g17]
  refine hb.mem _ (.inr (.inr (.inl hfr.1))) (fun hs ↦ ?_) id
  have hr := hok.rsp
  have hrm : (rspOf m).toNat = (rspOf (CX A D c m S bs d).m0).toNat := rfl
  have hSx : (CX A D c m S bs d).S = S := rfl
  unfold scratch at hs
  rw [hr1, inRange_iff (by rw [ChunkWalk.toNat_sub (by omega)]; omega), ChunkWalk.toNat_sub (by omega)] at hs
  have := hfr.2
  omega

/-- **A refused allocation**: from its return the claim runs to `handle_error`. -/
theorem nullStop {r : Nat} {Cs : List LibSite} (hmem : LibSite.c "malloc" (Host.addrOf (k + r)) VecExit ∈ Cs)
    (hA : AT A D c m S k bs d A' P g st) (hi : A'.i = r) {j : Nat} (hrax : A'.S.reg .rax = some (.var j)) (hj : g j = 0) (href : Host.refuses)
    (hw : Eventually (step1Acc (CX A D c m S bs d).Rd (CX A D c m S bs d).Wr Host.exe) VecExit st) :
    Eventually (Tr rt A D c ids tb m S bs) (ClaimNull Cs) st := by
  refine Eventually.of_imp (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) (ClaimNull.of_run hmem (by rw [hA.pc, hi]; rfl) ?_ href hw)
  exact (hA.m.regs .rax _ hrax).trans hj

end

end

end ProverX64V3Clmul.Whir.SumStrips
