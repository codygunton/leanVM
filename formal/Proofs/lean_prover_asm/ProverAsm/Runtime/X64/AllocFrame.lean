module

public import ProverAsm.Runtime.AllocCallee
public import ProverAsm.Runtime.X64.AllocCut
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The frame of a function that a claim calls

For the walk of a function that allocates (`AllocFn`) by its cuts (`At2`), entered at `m` with `S` bytes of stack, the bytes `R` and
`W`, and a frame of `F` bytes from which it calls:

- `OwnRs`: the regions `rs` of the cuts are the function's own bytes, off the stack below the frame (`LowStack`), which is its callees'. It gives
  the cuts' premises: `OwnRs.wf`, `.cutIn`, `.out`, and what a leaf wrote, `.ran`.
- `heapCall_frame`: such a call of the allocator; `alloc_ret`: the cut after it.
- `Framed.callEff`: what a callee in the form `AllocFn` did, for `At2.call_result`.
- `alloc_exit`: a `ret` leaf. `AllocFn.mono`: a contract under a stronger precondition.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The stack below a frame of `F` bytes. -/
def LowStack (S F : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (rspOf m - BitVec.ofNat 64 S) (S - F) q

/-- **The regions `rs` are the function's own**: mapped, off the stack below the frame, apart from each other; it may write those not in `ro`. -/
structure OwnRs [Kraken.Labels] (S F : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat) :
    Prop where
  noWrap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → NoWrap b n
  own : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → ∀ i < n, AllocRd S R W m [] (b + BitVec.ofNat 64 i) ∧
    ¬ LowStack S F m (b + BitVec.ofNat 64 i) ∧ (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome
  wr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → r ∉ ro → ∀ i < n,
    W (b + BitVec.ofNat 64 i) ∨ scratchRet m S (b + BitVec.ofNat 64 i)
  apart : ∀ (r r' : Nat) (b b' : BitVec 64) (n n' : Nat), r ∉ ro → r ≠ r' → rs[r]? = some (b, n) → rs[r']? = some (b', n') →
    Apart b n b' n'

/-- The ranges `L` lie in the regions of `sz` bytes that are not in `ro`. -/
def limOk (sz ro : List Nat) (L : List (Nat × Nat × Nat)) : Bool :=
  L.all fun q ↦ !ro.contains q.1 && decide (q.2.2 ≤ sz[q.1]?.getD 0)

/-- **The blocks `cs`**: data memory that does not wrap around, each ending below `2 ^ 64`. -/
def BlocksMapped (d : DataMem) (cs : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ cs, b.1 ≠ 0 ∧ 0 < b.2 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64

end

public section

/-! ## The stack -/

section
variable {S F Sr : Nat} {m d : MachineData} {q : BitVec 64}

theorem scratchRet_nat (hst : StackOk m S) : scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  obtain ⟨h0, h1, -⟩ := hst
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet
  rw [Sym.inRange_iff (by omega), e]
  omega

theorem lowStack_nat (hst : StackOk m S) (hF : F ≤ S) :
    LowStack S F m q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - F := by
  obtain ⟨h0, h1, -⟩ := hst
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold LowStack
  rw [Sym.inRange_iff (by omega), e]
  omega

/-- The frame's base. -/
theorem frame_nat (hst : StackOk m S) (hF : F ≤ S) : (rspOf m - BitVec.ofNat 64 F).toNat = (rspOf m).toNat - F := by
  obtain ⟨h0, h1, -⟩ := hst
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stack_mapped (hst : StackOk m S) (hq : scratchRet m S q) : (m.dmem.get? q).isSome := by
  have h := (scratchRet_nat hst).mp hq
  obtain ⟨h0, h1, h2⟩ := hst
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m - BitVec.ofNat 64 S) (a := q) (n := S + 8) (by omega) (by omega)
  exact h2 i hi

/-- **A callee's stack**, entered with RSP at the frame's base. -/
theorem callee_nat (hst : StackOk m S) (hS : Sr + F ≤ S) (hd : rspOf d = rspOf m - BitVec.ofNat 64 F) :
    Sr ≤ (rspOf d).toNat ∧ (rspOf d).toNat = (rspOf m).toNat - F ∧
      (∀ q, scratchRet d Sr q ↔ (rspOf m).toNat - F - Sr ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - F + 8) ∧
      ∀ q, scratch d Sr q ↔ (rspOf m).toNat - F - Sr ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - F := by
  have hF := frame_nat (F := F) hst (by omega)
  obtain ⟨h0, h1, -⟩ := hst
  have h3 : (rspOf m - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - F - Sr := by
    rw [BitVec.toNat_sub, hF, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [hd, hF]; omega, by rw [hd, hF], fun q ↦ ?_, fun q ↦ ?_⟩
  · unfold scratchRet
    rw [hd, Sym.inRange_iff (by omega), h3]
    omega
  · unfold scratch
    rw [hd, Sym.inRange_iff (by omega), h3]
    omega

theorem callee_ret (hst : StackOk m S) (hS : Sr + F ≤ S) (hd : rspOf d = rspOf m - BitVec.ofNat 64 F) (hq : scratchRet d Sr q) :
    scratchRet m S q := by
  have := ((callee_nat hst hS hd).2.2.1 q).mp hq
  exact (scratchRet_nat hst).mpr (by omega)

theorem callee_low (hst : StackOk m S) (hS : Sr + F ≤ S) (hd : rspOf d = rspOf m - BitVec.ofNat 64 F) (hq : scratch d Sr q) :
    LowStack S F m q := by
  have := ((callee_nat hst hS hd).2.2.2 q).mp hq
  exact (lowStack_nat hst (by omega)).mpr (by omega)

theorem callee_stackOk (hst : StackOk m S) (hS : Sr + F ≤ S) (hd : rspOf d = rspOf m - BitVec.ofNat 64 F)
    (hmap : ∀ q, scratchRet m S q → (d.dmem.get? q).isSome) : StackOk d Sr := by
  obtain ⟨h1, h2, h3, -⟩ := callee_nat hst hS hd
  refine ⟨h1, by have := hst.1; have := hst.2.1; omega, fun i hi ↦ hmap _ (callee_ret hst hS hd (inRange_base_add hi))⟩

/-- **A call of the allocator from the frame's base.** -/
theorem heapCall_frame {rt : Runtime} {st : MachineState} (hst : StackOk m S) (hS : rt.budget + F ≤ S)
    (hd : rspOf st.data = rspOf m - BitVec.ofNat 64 F) (hmap : ∀ q, scratchRet m S q → (st.data.dmem.get? q).isSome)
    (hdf : CallRule st.data) : HeapCall rt S rt.budget m st :=
  ⟨Nat.le_refl _, callee_stackOk hst hS hd hmap, fun _ hq ↦ callee_ret hst hS hd hq, hdf⟩

end

/-! ## The regions -/

section
variable [Kraken.Labels] {S F : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
  {r n i : Nat} {b q : BitVec 64}

/-- A byte of the claim's own is still data memory at a cut. -/
theorem own_mapped {d : DataMem} (hk : KeptRel (allocRel S R W m) m.dmem d) (hq : AllocRd S R W m [] q) (h : (m.dmem.get? q).isSome) :
    (d.get? q).isSome :=
  KeptRel.getRt (R := fun q ↦ ¬ AllocRd S R W m [] q) hk (fun hn ↦ hn hq) h

theorem OwnRs.wf (h : OwnRs S F R W m rs ro) {env : Env} (he : env.regions = rs) (hro : env.roRegions = ro)
    (hd : env.mem0 = m.dmem) : env.WFRo where
  noWrap r b n hr := h.noWrap r b n (he ▸ hr)
  mapped r b n hr i hi := by rw [hd]; exact (h.own r b n (he ▸ hr) i hi).2.2
  disjointOf r r' b b' n n' hw hne hr hr' := h.apart r r' b b' n n' (hro ▸ hw) hne (he ▸ hr) (he ▸ hr')

theorem OwnRs.out (h : OwnRs S F R W m rs ro) (hr : rs[r]? = some (b, n)) (hi : i < n) :
    ¬ AllocOut S R W m (LowStack S F m) (b + BitVec.ofNat 64 i) := fun ho ↦
  ho.elim (h.own r b n hr i hi).2.1 fun hn ↦ hn (h.own r b n hr i hi).1

theorem OwnRs.cutIn (h : OwnRs S F R W m rs ro) {c : Cut} {g : Nat → BitVec 64} (he : c.regions g = rs) (hro : c.ro = ro)
    (bs : List (BitVec 64 × Nat)) : c.In (AllocRd S R W m bs) (AllocWr S W m bs) g := fun r b n hr i hi ↦ by
  rw [he] at hr
  exact ⟨(h.own r b n hr i hi).1.nil, fun hw ↦ (h.wr r b n hr (hro ▸ hw) i hi).imp_right .inl⟩

/-- A byte in the ranges `L` of the regions. -/
theorem OwnRs.lim (h : OwnRs S F R W m rs ro) {env : Env} (he : env.regions = rs) {sz : List Nat} (hsz : rs.map (·.2) = sz)
    {L : List (Nat × Nat × Nat)} (hL : limOk sz ro L = true) (hq : InLim env L q) : W q ∨ scratchRet m S q := by
  obtain ⟨p, hp, b, n, hb, h1, h2⟩ := hq
  have hp' := List.all_eq_true.mp hL p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hp'
  rw [he] at hb
  have hs : sz[p.1]? = some n := by rw [← hsz, List.getElem?_map, hb]; rfl
  rw [hs, Option.getD_some] at hp'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := q) (n := n) (by omega) (by omega)
  exact h.wr p.1 b n hb hp'.1 i hi

/-- **What a leaf wrote.** -/
theorem OwnRs.ran (h : OwnRs S F R W m rs ro) {env : Env} (he : env.regions = rs) (hwf : env.WFRo) {sz : List Nat}
    (hsz : rs.map (·.2) = sz) {S' : SState} {d : MachineData} (hm : Match env S' d) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : limOk sz ro L = true) :
    SameOutside env.mem0 d.dmem (fun q ↦ W q ∨ scratchRet m S q) ∧ ∀ bs, Ran S W m bs env.mem0 d.dmem := by
  have hs := (hm.sameOutside_within hwf hw).mono fun _ hq ↦ h.lim he hsz hL hq
  exact ⟨hs, fun bs ↦ ⟨hs.mono fun _ hq ↦ hq.imp_right .inl, hm.kept_ro hwf⟩⟩

/-- RSP at the frame's base. -/
theorem rsp_base {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) (hr : S'.reg .rsp = some (.ptr 0 0))
    (hb : env.regions[0]? = some (b, n)) : rspOf d = b := by
  rw [show rspOf d = _ from hm.regs .rsp (.ptr 0 0) hr]
  show env.base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq hb]
  exact BitVec.add_zero _

/-! ## Calls -/

/-- **What a callee in the form `AllocFn` did**: it wrote its bytes `W'`, in the ranges `clim` of the cut's regions or below the frame. -/
theorem Framed.callEff {S' : Nat} {W' low : BitVec 64 → Prop} {st1 st2 : MachineState} {cs' : List (BitVec 64 × Nat)}
    (h : Framed S R W m [] S' W' st1.data st1.data.dmem cs' st2.data.dmem)
    (hsv : ∀ g, calleeSaved g = true → st2.data.regs.get64 g = st1.data.regs.get64 g) {E : Env} {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} {clim : List (Nat × Nat × Nat)} (hW : ∀ q, W' q ∨ scratchRet st1.data S' q → InLim E clim q ∨ low q)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      AllocRd S R W m [] (b + BitVec.ofNat 64 i) ∧ ¬ low (b + BitVec.ofNat 64 i)) :
    CallEff E (AllocOut S R W m low) m B g' p clim (AllocOut S R W m low) st1.data st2.data (allocRel S R W m) where
  frame q hq := by
    have hr : AllocRd S R W m [] q := Classical.byContradiction fun hn ↦ hq (.inr (.inl (.inr hn)))
    have hn : ¬ (W' q ∨ scratchRet st1.data S' q) := fun hw ↦ (hW q hw).elim (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr (.inl (.inl h)))
    exact h.same q hr (fun h ↦ hn (.inl h)) fun h ↦ hn (.inr h)
  rc q hq := .inl hq
  apart r b n hr i hi hq := hq.elim (hreg r b n hr i hi).2 fun hn ↦ hn (hreg r b n hr i hi).1
  kept := KeptOff.map_rt (R := fun q ↦ ¬ AllocRd S R W m [] q) (f := fun Q q ↦ AllocOut S R W m low q ∧ (Q q ∨ Unm m q))
    (fun _ hq hm ↦ h.mapped _ (Classical.not_not.1 hq) hm) fun _ hq ↦ ⟨.inr hq, .inl hq⟩
  saved := hsv

end

section
variable [Host] {rt : Runtime} {k S F : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}

/-- **The cut `B` after a call of the allocator** from the frame's base, RAX the ghost `j`. -/
theorem alloc_ret (hO : OwnRs S F R W m rs ro) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 st2 : MachineState}
    (hA : At2 k m F (AllocOut S R W m (LowStack S F m)) (fun _ _ ↦ False) A P g st (allocRel S R W m)) (hreg : A.regions g = rs)
    {Sc : SState} (hm : Match (A.envAt k g st.data) Sc st1.data) (hst : StackOk m S) {Sr : Nat} (hS : Sr + F ≤ S)
    (hd : rspOf st1.data = rspOf m - BitVec.ofNat 64 F) (hret : retOf st1.data = Host.addrOf (k + B.i)) {bs : List (BitVec 64 × Nat)}
    (hq : CallBack S Sr R W m bs (fun _ ↦ False) st1 st2) {j p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [(.rax, j)] [] A B p Sc lim [] [] = true) (hfr : B.rs.length ≤ p) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ []).all (covered [] (exOf [(.rax, j)] []) A B) = true)
    (hP : P' (gC [] [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) :
    At2 k m F (AllocOut S R W m (LowStack S F m)) (fun _ _ ↦ False) B P' (gC [] [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2
      (allocRel S R W m) := by
  refine At2.call_result (Qc := fun _ d ↦ d = st2.data)
    (Rc := fun q ↦ scratch st1.data Sr q ∨ ¬ AllocRd S R W m bs q) hA hm rfl hok (hq.pc.trans hret) hq.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  refine ⟨hq.callEff (fun q h ↦ callee_low hst hS hd h) (fun _ h ↦ h.elim) fun r b n hr i hi ↦ ?_,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none hfr, fun q hq ↦ absurd (hal ▸ hq) List.not_mem_nil,
    fun q hq ↦ absurd (hbd ▸ hq) List.not_mem_nil,
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, j)] []) (gC_gok _ _ _ _ _) hcov (h.elim id False.elim)), hP⟩
  have ho := hO.own r b n (hreg ▸ hr) i hi
  exact ⟨ho.1.nil, fun hs ↦ ho.2.1 (callee_low hst hS hd hs)⟩

/-- **A `ret` leaf**: the function's return, and what the last segment wrote. -/
theorem alloc_exit (hO : OwnRs S F R W m rs ro) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m F (AllocOut S R W m (LowStack S F m)) (fun _ _ ↦ False) A P g st (allocRel S R W m)) (hreg : A.regions g = rs)
    {Sc : SState} (hm : Match (A.envAt k g st.data) Sc st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk F A.toCut Sc (.var 16) lim = true) {sz : List Nat} (hsz : rs.map (·.2) = sz) (hL : limOk sz ro lim = true) :
    (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ ∀ g, calleeSaved g = true → st'.data.regs.get64 g = m.regs.get64 g) ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ W q ∨ scratchRet m S q) ∧ ∀ bs, Ran S W m bs st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sc lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  exact ⟨⟨h1, h2, h3.regs⟩, hO.ran hreg hA.wf hsz hm hw hL⟩

end

/-! ## Blocks -/

theorem BlocksMapped.kept {d d' : DataMem} {cs : List (BitVec 64 × Nat)} (h : BlocksMapped d cs) (hk : Kept d d') : BlocksMapped d' cs :=
  fun b hb ↦ ⟨(h b hb).1, (h b hb).2.1, fun i hi ↦ hk _ ((h b hb).2.2.1 i hi), (h b hb).2.2.2⟩

theorem NewBlock.blocks [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d : DataMem}
    {p : BitVec 64} {n : Nat} (h : NewBlock S R W m bs d p n) : BlocksMapped d [(p, n)] := fun b hb ↦ by
  obtain rfl := List.mem_singleton.mp hb
  exact ⟨h.ne, h.pos, h.mapped, h.noWrap, h.top⟩

/-- Bytes of a block that a run left alone. -/
theorem bytesAt_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} {l : List UInt8} (h : BytesAt d p l) (hn : l.length ≤ n)
    (he : ∀ q, InRange p n q → d'.get? q = d.get? q) : BytesAt d' p l := fun i hi ↦
  (he _ (inRange_base_add (Nat.lt_of_lt_of_le hi hn))).trans (h i hi)

/-! ## Contracts -/

/-- **A contract for a stronger precondition and a weaker postcondition.** -/
theorem AllocFn.mono [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {stop : MachineState → Prop} {k : Nat} {entry : Int64}
    {P P' : (BitVec 64 → Prop) → (BitVec 64 → Prop) → List (BitVec 64 × Nat) → MachineData → Prop}
    {Q Q' : MachineData → List (BitVec 64 × Nat) → MachineData → Prop} (h : AllocFn rt S tb stop k entry P Q)
    (hP : ∀ R W cs m, P' R W cs m → P R W cs m) (hQ : ∀ R W cs m cs' m', P' R W cs m → Q m cs' m' → Q' m cs' m') :
    AllocFn rt S tb stop k entry P' Q' := fun R W cs m hp ↦
  AllocGo.mono (fun _ _ h ↦ h) (fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, hQ R W cs m _ _ hp h4⟩) _ _ _ (h R W cs m (hP R W cs m hp))

end

#guard_axioms alloc_ret
#guard_axioms alloc_exit
#guard_axioms Framed.callEff
#guard_axioms AllocFn.mono

end ProverAsm.Runtime
