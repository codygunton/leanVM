module

public import ProverAsm.Runtime.X64.AllocFrame
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `finish_grow` in a claim

`FinishGrow` proves `lean_vm_core`'s `finish_grow` as one call of the machine. Here it is a function that a claim calls while other claims run
(`AllocFn`): its walks read and write only its stack, its result's 24 bytes at RDI (`W`) and the GOT slots of `malloc` and `realloc`, and its one
call of the allocator ends a segment. The cuts, the walks and the tests' facts are `FinishGrow`'s.

- `FgIn`: the entry. The claim gives the old block `cs` (none for the capacity 0), which it may move.
- `FgOut`: the return. The result is the error `1`, and the claim has the old block still; or `0` and a new block, which replaces it.
- `fg_alloc_relabel`: the contract, for each copy whose code is `lean_vm_core`'s with its labels renamed; `fg_alloc`, `fg_alloc_verifier`: two copies.

The leaves' lemmas serve a frame of `F` bytes, as `FinishGrow`'s do.
-/

namespace ProverAsm.Runtime.X64.FinishGrow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FinishGrowCore

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **The GOT slots of `malloc` and `realloc`**: each holds its function, off the `S` bytes of stack. -/
def GrowGot (S : Nat) (m : MachineData) : Prop :=
  ∀ l ∈ ["malloc", "realloc"], WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
    ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m S q

/-- **`finish_grow`'s entry but for the layout arguments**: the result's 24 bytes at RDI are `W`'s, off the stack and the GOT slots; the old block
is `cs`, off the function's own bytes. -/
structure FgBase (size S : Nat) (R W : BitVec 64 → Prop) (cs : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  df : CallRule m
  stack : StackOk m S
  got : GrowGot S m
  outMap : Mapped m.dmem (reg m .rdi) 24
  outNw : NoWrap (reg m .rdi) 24
  out : ∀ q, InRange (reg m .rdi) 24 q → W q ∧ ¬ scratchRet m S q ∧ ∀ l ∈ ["malloc", "realloc"], ¬ InRange (gotAddr l) 8 q
  blocks : cs = old size m
  off : ∀ q, InWords cs q → ¬ AllocRd S R W m [] q

/-- **`finish_grow`'s entry**, for elements of `size` bytes. -/
structure FgIn (size S : Nat) (R W : BitVec 64 → Prop) (cs : List (BitVec 64 × Nat)) (m : MachineData) : Prop
    extends FgBase size S R W cs m where
  args : FgArgs size m

end

/-- **`finish_grow`'s return**, for the alignment `al`: the error `1` and the old block, the error's first word not `0` when the layout is valid; or `0`
and a new block of `n = size · new_cap` bytes with `n + al ≤ 2 ^ 63`, aligned as `malloc`'s, which starts with the old block's bytes. -/
def FgOut [Host] (size al : Nat) (m : MachineData) (cs' : List (BitVec 64 × Nat)) (m' : MachineData) : Prop :=
  let n := nbOf size m; let q := word m'.dmem (reg m .rdi + 8#64)
  m'.df = false ∧
    ((word m'.dmem (reg m .rdi) = 1#64 ∧ cs' = old size m ∧ (n + al ≤ 2 ^ 63 → q ≠ 0 ∧ Host.refuses)) ∨
      (word m'.dmem (reg m .rdi) = 0#64 ∧ n + al ≤ 2 ^ 63 ∧ MallocAligned n q ∧ BlocksMapped m'.dmem [(q, n)] ∧
        BytesAt m'.dmem q (NativeRustcX64.bytesOf m.dmem (reg m .rdx) (min (size * (reg m .rsi).toNat) n)) ∧ cs' = [(q, n)]))

/-- Before the call of `malloc`: the capacity is `0`, the size passed its test. -/
def MalQ (size : Nat) (m0 : MachineData) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi = 0 ∧ nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63

/-- After the allocator, RAX the ghost 20: it failed and the function has the old block, or it gave a block. -/
def PostQ [Host] (size S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (cs' : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63 ∧
    ((g 20 = 0 ∧ cs' = old size m0 ∧ Host.refuses) ∨
      (NewBlock S R W m0 [] d.dmem (g 20) (nbOf size m0) ∧ MallocAligned (nbOf size m0) (g 20) ∧
        BytesAt d.dmem (g 20) (NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) (min (size * (reg m0 .rsi).toNat) (nbOf size m0))) ∧
        cs' = [(g 20, nbOf size m0)]))

end

public section

section
variable [Host] {S S' : Nat} {m m' : MachineData}

theorem growGot_heap {l : Label} (hl : l ∈ ["malloc", "realloc"]) {q : BitVec 64} (hq : InRange (gotAddr l) 8 q) : HeapGot q :=
  ⟨l, fgGot_sub.subset hl, by rintro rfl; revert hl; decide, hq⟩

/-- The slots at a later state, whose stack is in the first one's. -/
theorem GrowGot.move (h : GrowGot S m) (hd : ∀ q, HeapGot q → m'.dmem.get? q = m.dmem.get? q)
    (hs : ∀ q, scratchRet m' S' q → scratchRet m S q) : GrowGot S' m' := fun l hl ↦ by
  obtain ⟨h1, h2, h3⟩ := h l hl
  exact ⟨LocalJob.wordAt_congr h1 fun j hj ↦ hd _ (growGot_heap hl (inRange_base_add hj)), h2, fun q hq h ↦ h3 q hq (hs q h)⟩

theorem GrowGot.byte (h : GrowGot S m) : ∀ l ∈ ["malloc", "realloc"], ∀ i < 8,
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = some (byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi ↦ by
  rw [(h l hl).1.get? hi]
  unfold byteOf
  rw [Nat.pow_mul]

omit [Host] in
/-- The bytes of a word. -/
theorem word_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ q, InRange a 8 q → d'.get? q = d.get? q) : word d' a = word d a := by
  unfold word
  rw [loadInt_congr fun i hi ↦ h _ (inRange_base_add hi)]

end

section
variable [Host] {k : Nat} {rt : Runtime} {F S size : Nat} {R W : BitVec 64 → Prop} {cs : List (BitVec 64 × Nat)} {m0 : MachineData}
  {tb : BitVec 64} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} {ρ : Label → Label}

/-- **The cuts' regions are the function's own.** -/
theorem FgBase.own (h : FgBase size S R W cs m0) (hF : F ≤ S) : OwnRs S F R W m0 (frameRs F m0) [2, 3] := by
  have hst := h.stack
  have hF' := frame_nat hst hF
  have h0 := hst.1
  have h1 := hst.2.1
  have low : ∀ q, LowStack S F m0 q → scratchRet m0 S q := fun q hq ↦ by
    have := (lowStack_nat hst hF).mp hq
    exact (scratchRet_nat hst).mpr (by omega)
  have frame : ∀ i < F + 8, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) ∧
      ¬ LowStack S F m0 (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i := by
      rw [toNat_add_ofNat _ _ (by omega), hF']
    rw [scratchRet_nat hst, lowStack_nat hst hF, e]
    omega
  have out : ∀ i < 24, _ := fun i hi ↦ h.out _ (inRange_base_add (b := reg m0 .rdi) hi)
  have slot : ∀ l ∈ ["malloc", "realloc"], ∀ i < 8, HeapGot (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    ⟨growGot_heap hl (inRange_base_add hi), (h.got l hl).2.2 _ (inRange_base_add hi)⟩
  have hm : "malloc" ∈ ["malloc", "realloc"] := by simp
  have hr : "realloc" ∈ ["malloc", "realloc"] := by simp
  -- the four regions, one by one
  have each : ∀ {Q : Nat → BitVec 64 → Nat → Prop}, Q 0 (rspOf m0 - BitVec.ofNat 64 F) (F + 8) → Q 1 (reg m0 .rdi) 24 →
      Q 2 (gotAddr "malloc") 8 → Q 3 (gotAddr "realloc") 8 → ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (frameRs F m0)[r]? = some (b, n) → Q r b n := by
    intro Q q0 q1 q2 q3 r b n hb
    rcases r with _ | _ | _ | _ | r <;> simp only [frameRs, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> assumption
  have pos : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (frameRs F m0)[r]? = some (b, n) → 0 < n :=
    each (Q := fun _ _ n ↦ 0 < n) (by omega) (by omega) (by omega) (by omega)
  refine ⟨each (Q := fun _ b n ↦ NoWrap b n) (by unfold NoWrap; omega) h.outNw (h.got _ hm).2.1 (h.got _ hr).2.1,
    each (Q := fun _ b n ↦ ∀ i < n, _) (fun i hi ↦ ⟨.inr (.inr (.inl (frame i hi).1)), (frame i hi).2, stack_mapped hst (frame i hi).1⟩)
      (fun i hi ↦ ⟨.inr (.inl (out i hi).1), fun hq ↦ (out i hi).2.1 (low _ hq), h.outMap i hi⟩)
      (fun i hi ↦ ⟨.inr (.inr (.inr (.inl (slot _ hm i hi).1))), fun hq ↦ (slot _ hm i hi).2 (low _ hq), (h.got _ hm).1.1 i hi⟩)
      (fun i hi ↦ ⟨.inr (.inr (.inr (.inl (slot _ hr i hi).1))), fun hq ↦ (slot _ hr i hi).2 (low _ hq), (h.got _ hr).1.1 i hi⟩),
    each (Q := fun r b n ↦ r ∉ [2, 3] → ∀ i < n, _) (fun _ i hi ↦ .inr (frame i hi).1) (fun _ i hi ↦ .inl (out i hi).1)
      (fun hn ↦ absurd (by decide) hn) (fun hn ↦ absurd (by decide) hn), fun r r' b b' n n' hro hne hb hb' ↦ ?_⟩
  -- a region that is written is the frame, whose bytes are the stack's, or the result
  have sep : ∃ Q : BitVec 64 → Prop, (∀ i < n, Q (b + BitVec.ofNat 64 i)) ∧ ∀ i < n', ¬ Q (b' + BitVec.ofNat 64 i) := by
    have h0' : r = 0 → ∀ i < n', ¬ scratchRet m0 S (b' + BitVec.ofNat 64 i) :=
      each (Q := fun r' b' n' ↦ r ≠ r' → r = 0 → ∀ i < n', ¬ scratchRet m0 S (b' + BitVec.ofNat 64 i))
        (fun h h' ↦ absurd h' h) (fun _ _ i hi ↦ (out i hi).2.1) (fun _ _ i hi ↦ (slot _ hm i hi).2)
        (fun _ _ i hi ↦ (slot _ hr i hi).2) r' b' n' hb' hne
    have h1' : r = 1 → ∀ i < n', ¬ InRange (reg m0 .rdi) 24 (b' + BitVec.ofNat 64 i) :=
      each (Q := fun r' b' n' ↦ r ≠ r' → r = 1 → ∀ i < n', ¬ InRange (reg m0 .rdi) 24 (b' + BitVec.ofNat 64 i))
        (fun _ _ i hi hq ↦ (h.out _ hq).2.1 (frame i hi).1) (fun h h' ↦ absurd h' h)
        (fun _ _ i hi hq ↦ (h.out _ hq).2.2 _ hm (inRange_base_add hi)) (fun _ _ i hi hq ↦ (h.out _ hq).2.2 _ hr (inRange_base_add hi))
        r' b' n' hb' hne
    revert hro h0' h1'
    exact each (Q := fun r b n ↦ r ∉ [2, 3] → (r = 0 → ∀ i < n', ¬ scratchRet m0 S (b' + BitVec.ofNat 64 i)) →
        (r = 1 → ∀ i < n', ¬ InRange (reg m0 .rdi) 24 (b' + BitVec.ofNat 64 i)) →
        ∃ Q : BitVec 64 → Prop, (∀ i < n, Q (b + BitVec.ofNat 64 i)) ∧ ∀ i < n', ¬ Q (b' + BitVec.ofNat 64 i))
      (fun _ h _ ↦ ⟨scratchRet m0 S, fun i hi ↦ (frame i hi).1, h rfl⟩) (fun _ _ h ↦ ⟨InRange (reg m0 .rdi) 24, fun i hi ↦ inRange_base_add hi, h rfl⟩)
      (fun hn ↦ absurd (by decide) hn) (fun hn ↦ absurd (by decide) hn) r b n hb
  obtain ⟨Q, hQ, hQ'⟩ := sep
  exact ProverAsm.Runtime.X64.Reserve.apart_of (P := Q) (Q := fun x ↦ ¬ Q x) (pos _ _ _ hb) (pos _ _ _ hb') hQ hQ' fun _ h h' ↦ h' h

/-- The sizes of the regions. -/
theorem frameRs_sizes : (frameRs F m0).map (·.2) = [F + 8, 24, 8, 8] := by
  unfold frameRs
  rfl

/-- **The entry.** -/
theorem FgBase.entry_at (h : FgBase size S R W cs m0) (hF : F ≤ S) (ret : Nat) :
    At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgEntry F ret) (fun _ d ↦ d.df = false) (g0 F m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0) :=
  have hO := h.own hF
  (At2.entry2 (rest := [(5, 24)]) (labs := gotLabs ["malloc", "realloc"]) (lw := gotWords 1 ["malloc", "realloc"]) (ret := ret)
    (ro := gotRo 1 2) (hO.wf (entry_regions F ret m0) rfl rfl)
    (entryGot_words (rest := [(5, 24)]) (syms := ["malloc", "realloc"]) (ret := ret) (k := k) h.got.byte)
    (fun _ _ _ hr _ hi ↦ hO.out ((entry_regions F ret m0) ▸ hr) hi) h.df.df).toRel

/-! ## The leaves of a copy -/

/-- **The entry's edge to the call of `malloc`**, capacity `0`. -/
theorem mal_at {ret i r : Nat} {regs : List (Reg64 × Sym)} {words : List Write} (h : FgIn size S R W cs m0)
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgEntry F ret) (fun _ d ↦ d.df = false) (g0 F m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0))
    {S' : SState} {st' : MachineState} (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st'.data) (hpc : st'.pc = Host.addrOf (k + i))
    (hcap : (cZero (.var 4)).eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true)
    (hok : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true)
    (hedge : edgeOk2 [] (fgEntry F ret) (fgMid F regs words i r []) 4 S' [(0, 0, F)] = true)
    (hcov : ((fgEntry F ret).dirty ++ [(0, 0, F)]).all (covered [] [] (fgEntry F ret) (fgMid F regs words i r [])) = true) :
    At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words i r []) (MalQ size m0)
      (gOf [] ((fgEntry F ret).envAt k (g0 F m0) m0)) st' (allocRel S R W m0) :=
  hA.next (B := fgMid F regs words i r []) hm hpc (σ := []) (p := 4) (lim := [(0, 0, F)])
    hedge (fresh2_none (Nat.le_refl 4)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (l := (fgEntry F ret).dirty ++ [(0, 0, F)]) (fun _ _ ↦ rfl) hcov (h.elim id False.elim)))
    ⟨hm.df.trans hA.p, of_decide_eq_true (cap_spec h.args hA.fixed rfl hcap).symm, (size_ok rfl h.args hA.fixed hok).1⟩

/-- **The cut after the allocator's return**, from the walk's leaf `hm` at the call. -/
theorem ret_at {A : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S' : SState}
    {ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bs cs' : List (BitVec 64 × Nat)} (h : FgIn size S R W cs m0)
    (hS : rt.budget + F ≤ S)
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH A PA g st (allocRel S R W m0)) (hreg : A.regions g = frameRs F m0)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F)
    (hret : retOf st1.data = Host.addrOf (k + ret)) (hq : CallBack S rt.budget R W m0 bs (fun _ ↦ False) st1 st2)
    (hcall : callOk2 [] [(.rax, 20)] [] A (fgMid F regs words ret 0 [(.rax, .var 20)]) 4 S' [(0, 0, F)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [(.rax, 20)] []) A (fgMid F regs words ret 0 [(.rax, .var 20)])) = true)
    (hP : ∀ g', g' 20 = reg st2.data .rax → PostQ size S R W m0 cs' g' st2.data) :
    ∃ g', At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words ret 0 [(.rax, .var 20)]) (PostQ size S R W m0 cs') g' st2
      (allocRel S R W m0) := by
  refine ⟨gC [] [(.rax, 20)] [] (A.envAt k g st.data) st2.data, alloc_ret (B := fgMid F regs words ret 0 [(.rax, .var 20)])
    (P' := PostQ size S R W m0 cs') (h.own (by omega)) hA hreg hm h.stack hS hsp hret hq hcall (Nat.le_refl 4) rfl rfl hcov (hP _ ?_)⟩
  simp [gC, NativeRustcX64.reg]

/-- **The entry's call of `realloc`**, capacity not `0`: the walk goes on from the cut `postR`, in each state that the return allows. -/
theorem realloc_go {ret n : Nat} {regs : List (Reg64 × Sym)} {words : List Write} (h : FgIn size S R W cs m0) (hS : rt.budget + F ≤ S) (hF16 : F % 16 = 0)
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgEntry F ret) (fun _ d ↦ d.df = false) (g0 F m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0))
    {S' : SState} {st1 : MachineState} (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st1.data)
    (hpc : Stop.Ok ((fgEntry F ret).envAt k (g0 F m0) m0) k st1 (.call "realloc" ret))
    (hcap : (cZero (.var 4)).eval ((fgEntry F ret).envAt k (g0 F m0) m0) = false)
    (hok : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some (.var 3)) (hrsi : S'.reg .rsi = some nbytes) (hwl : writesWithin S' [(0, 0, F)] = true)
    (hcall : callOk2 [] [(.rax, 20)] [] (fgEntry F ret) (fgMid F regs words ret 0 [(.rax, .var 20)]) 4 S' [(0, 0, F)] [] [] = true)
    (hcov : ((fgEntry F ret).dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [(.rax, 20)] []) (fgEntry F ret)
      (fgMid F regs words ret 0 [(.rax, .var 20)])) = true)
    (cont : ∀ g' st2 cs', At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words ret 0 [(.rax, .var 20)])
      (PostQ size S R W m0 cs') g' st2 (allocRel S R W m0) → AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End n cs' st2) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End (n + 1) cs st1 := by
  have hO := h.own (F := F) (by omega)
  obtain ⟨hb, hn⟩ := size_ok rfl h.args hA.fixed hok
  have hcs : cs = [(reg m0 .rdx, size * (reg m0 .rsi).toNat)] :=
    h.blocks.trans (old_of_ne (of_decide_eq_false (cap_spec h.args hA.fixed rfl hcap).symm))
  have hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := rsp_base hm hrsp (n := F + 8) (by
    show ((fgEntry F ret).regions (g0 F m0))[0]? = _
    rw [entry_regions]; rfl)
  have hrdi1 : reg st1.data .rdi = reg m0 .rdx := (hm.regs .rdi (.var 3) hrdi).trans (ghosts h.args hA.fixed).2.2.2.1
  have hrsi1 : (reg st1.data .rsi).toNat = nbOf size m0 := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm.regs .rsi nbytes hrsi]; exact hn
  have hso := (hO.ran (entry_regions F ret m0) hA.wf frameRs_sizes hm hwl (by simp [limOk])).1
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hby0 : ∀ i < size * (reg m0 .rsi).toNat, st1.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi ↦ hso _ fun hw ↦
    h.off _ ⟨_, by rw [hcs]; exact List.mem_singleton_self _, inRange_base_add hi⟩ (.inr (hw.imp_right .inl))
  rw [AllocGo]
  refine .done _ (.inr ⟨.refl _, .realloc (S' := rt.budget)
    (heapCall_frame h.stack hS hsp (fun q hq ↦ hk1 q (stack_mapped h.stack hq)) (by call_rule hm.df.trans hA.p)) hpc.1
    (b := (reg m0 .rdx, size * (reg m0 .rsi).toNat)) (by rw [hcs]; exact List.mem_singleton_self _) hrdi1
    (by rw [hrsi1]; exact Nat.lt_of_lt_of_le h.args.al.1 h.args.fit) fun st2 bs' hq ↦ ⟨trivial, ?_⟩⟩)
  rcases hq with ⟨h0, hq, rfl, hr'⟩ | ⟨hq, hnew, hal, hby, rfl⟩
  · obtain ⟨g', hA'⟩ := ret_at h hS hA (entry_regions F ret m0) hm hsp hpc.2 hq hcall hcov fun g' hg ↦ ⟨hq.df, hb, .inl ⟨hg.trans h0, h.blocks, hr'⟩⟩
    exact cont g' st2 _ hA'
  · have he : cs.erase (reg m0 .rdx, size * (reg m0 .rsi).toNat) = [] := by rw [hcs, List.erase_cons_head]
    rw [he] at hq hnew ⊢
    rw [hrsi1] at hnew hal hby ⊢
    rw [bytesOf_congr (d := m0.dmem) fun i hi ↦ hby0 i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))] at hby
    obtain ⟨g', hA'⟩ := ret_at h hS hA (entry_regions F ret m0) hm hsp hpc.2 hq hcall hcov fun g' hg ↦ ⟨hq.df, hb, .inr (by rw [hg]; exact ⟨hnew, hal, hby, rfl⟩)⟩
    exact cont g' st2 _ hA'

/-- **The call of `malloc`**, capacity `0`: the walk goes on from the cut `postM`. -/
theorem malloc_go {i r n : Nat} {regs : List (Reg64 × Sym)} {words : List Write} (h : FgIn size S R W cs m0) (hS : rt.budget + F ≤ S) (hF16 : F % 16 = 0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words i r []) (MalQ size m0) g st (allocRel S R W m0))
    {S' : SState} {st1 : MachineState} (hm : Match ((fgMid F regs words i r []).envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok ((fgMid F regs words i r []).envAt k g st.data) k st1 (.call "malloc" r)) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some nbytes)
    (hcall : callOk2 [] [(.rax, 20)] [] (fgMid F regs words i r []) (fgMid F regs words r 0 [(.rax, .var 20)]) 4 S' [(0, 0, F)] [] [] = true)
    (hcov : ((fgMid F regs words i r []).dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [(.rax, 20)] []) (fgMid F regs words i r [])
      (fgMid F regs words r 0 [(.rax, .var 20)])) = true)
    (cont : ∀ g' st2 cs', At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words r 0 [(.rax, .var 20)])
      (PostQ size S R W m0 cs') g' st2 (allocRel S R W m0) → AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End n cs' st2) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End (n + 1) cs st1 := by
  have hO := h.own (F := F) (by omega)
  obtain ⟨hdf, hc0, hb⟩ := hA.p
  have hcs : cs = [] := h.blocks.trans (old_of_eq hc0)
  have hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := rsp_base hm hrsp (n := F + 8) (by
    show ((fgMid F regs words i r []).regions g)[0]? = _
    rw [mid_regions hA]; rfl)
  have hrdi1 : (reg st1.data .rdi).toNat = nbOf size m0 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi nbytes hrdi]
    exact nbytes_toNat rfl h.args hA.fixed hb
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  rw [AllocGo]
  refine .done _ (.inr ⟨.refl _, .malloc (S' := rt.budget)
    (heapCall_frame h.stack hS hsp (fun q hq ↦ hk1 q (own_mapped hA.kept (.inr (.inr (.inl hq))) (stack_mapped h.stack hq)))
      (by call_rule hm.df.trans hdf)) hpc.1 (by rw [hrdi1]; exact Nat.lt_of_lt_of_le h.args.al.1 h.args.fit) fun st2 bs' hq hres ↦ ⟨trivial, ?_⟩⟩)
  rcases hres with ⟨h0, rfl, hr'⟩ | ⟨hnew, hal, rfl⟩
  · obtain ⟨g', hA'⟩ := ret_at h hS hA (mid_regions hA) hm hsp hpc.2 hq hcall hcov fun g' hg ↦ ⟨hq.df, hb, .inl ⟨hg.trans h0, h.blocks, hr'⟩⟩
    exact cont g' st2 _ hA'
  · rw [hrdi1] at hnew hal ⊢
    rw [hcs] at hnew ⊢
    obtain ⟨g', hA'⟩ := ret_at h hS hA (mid_regions hA) hm hsp hpc.2 hq hcall hcov fun g' hg ↦ ⟨hq.df, hb, .inr (by
      rw [hg]
      exact ⟨hnew, hal, fun j hj ↦ by simp [hc0, NativeRustcX64.bytesOf] at hj, rfl⟩)⟩
    exact cont g' st2 _ hA'

/-- What the function returns, for `AllocFn`. -/
abbrev FgRet (size : Nat) (m0 : MachineData) (cs' : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧
    FgOut size (reg m0 .r8).toNat m0 cs' st.data

/-- **The entry's error**: a size that overflows writes `1` at the result and returns; the segment end is left unused. -/
theorem err_go {ret : Nat} (h : FgIn size S R W cs m0) (hF : F ≤ S)
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgEntry F ret) (fun _ d ↦ d.df = false) (g0 F m0) ⟨m0, Host.addrOf k⟩
      (allocRel S R W m0))
    {S' : SState} {st' : MachineState} (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((fgEntry F ret).envAt k (g0 F m0) m0)))
    (hc : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = false)
    (hok : exitOk F (fgEntry F ret).toCut S' (.var 16) [(0, 0, F), (1, 0, 24)] = true)
    (hw : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 1, t)) :
    Ran S W m0 cs m0.dmem st'.data.dmem ∧ AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (FgRet size m0) 1 cs st' := by
  have hreg : ((fgEntry F ret).envAt k (g0 F m0) m0).regions = frameRs F m0 := entry_regions F ret m0
  obtain ⟨⟨h1, h2, h3⟩, -, hr⟩ := alloc_exit (h.own hF) hA (entry_regions F ret m0) hm hpc hok frameRs_sizes (by simp [limOk])
  have hw1 := word_at hm (r := 1) (off := 0) (v := .lit 1) (by rw [hreg]; rfl) (by decide) hw
  rw [BitVec.add_zero] at hw1
  refine ⟨hr cs, AllocGo.pad (k := 0) 1 st' fun d' hd ↦ ⟨trivial, ?_⟩⟩
  rw [AllocGo]
  refine .done _ (.inr ⟨.refl _, h1, h2, h3, hm.df.trans hA.p, .inl ⟨?_, h.blocks, fun hle ↦ ?_⟩⟩)
  · refine (word_congr fun q hq ↦ hd q (.inr (.inl (h.out q ?_).1))).trans hw1
    unfold InRange at hq ⊢
    omega
  · have hok' := cOk_of_le (env := (fgEntry F ret).envAt k (g0 F m0) m0) (by
      show (g0 F m0 9).toNat * (g0 F m0 2).toNat + (g0 F m0 8).toNat ≤ 2 ^ 63
      rw [(ghosts h.args hA.fixed).2.1, show g0 F m0 8 = reg m0 .r8 from hA.fixed.regs .r8]
      exact hle)
    exact absurd (hok'.symm.trans hc) (by decide)

/-- **After the allocator, the return**: the error `1` when it failed, else `0` and the block. -/
theorem post_ret (h : FgIn size S R W cs m0) (hF : F ≤ S) {regs : List (Reg64 × Sym)} {words : List Write} {i : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {cs' : List (BitVec 64 × Nat)}
    (hA : At2 k m0 F (AllocOut S R W m0 (LowStack S F m0)) NoH (fgMid F regs words i 0 [(.rax, .var 20)]) (PostQ size S R W m0 cs') g st
      (allocRel S R W m0))
    (hm : Match ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data))) {b : Bool}
    (hz : (SBool.not (cZero (.var 20))).eval ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) = b)
    (hok : exitOk F (fgMid F regs words i 0 [(.rax, .var 20)]).toCut S' (.var 16) [(1, 0, 24)] = true)
    (hw0 : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit (if b then 0 else 1), t))
    (hw8 : ∀ t < 8, findWrite 1 (8 + t) S'.mem = some (.var (if b then 20 else 8), t)) :
    Ran S W m0 cs' st.data.dmem st'.data.dmem ∧ FgRet size m0 cs' st' := by
  have hreg : ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data).regions = frameRs F m0 := mid_regions hA
  obtain ⟨hdf, hb, hcase⟩ := hA.p
  obtain ⟨⟨h1, h2, h3⟩, hso, hr⟩ := alloc_exit (h.own hF) hA (mid_regions hA) hm hpc hok frameRs_sizes (by simp [limOk])
  have h0 := word_at hm (r := 1) (off := 0) (by rw [hreg]; rfl) (by decide) hw0
  have h8 := word_at hm (r := 1) (off := 8) (by rw [hreg]; rfl) (by decide) hw8
  rw [BitVec.add_zero] at h0
  replace h8 : word st'.data.dmem (reg m0 .rdi + 8#64) = g (if b then 20 else 8) := h8
  have h20 : b = !decide (g 20 = 0) := by
    rw [← hz]
    exact congrArg (!·) (cZero_spec (x := .var 20) rfl)
  refine ⟨hr cs', h1, h2, h3, hm.df.trans hdf, ?_⟩
  rcases hcase with ⟨hg, hcs, hcause⟩ | ⟨hnew, hal, hby, hcs⟩
  · obtain rfl : b = false := by rw [h20, hg]; rfl
    refine .inl ⟨h0, hcs, fun _ ↦ ⟨fun hq ↦ ?_, hcause⟩⟩
    rw [h8] at hq
    have h8' : g 8 = 0 := hq
    rw [show g 8 = reg m0 .r8 from hA.fixed.regs .r8] at h8'
    have := h.args.al.1
    rw [h8'] at this
    exact absurd this (by decide)
  · obtain rfl : b = true := by rw [h20, decide_eq_false hnew.ne]; rfl
    replace h8 : word st'.data.dmem (reg m0 .rdi + 8#64) = g 20 := h8
    refine .inr ⟨h0, hb, ?_⟩
    rw [h8]
    refine ⟨hal, hnew.blocks.kept (hm.kept_ro hA.wf), bytesAt_keep (n := nbOf size m0) hby ?_ fun q hq ↦
      hso q fun hw ↦ hnew.off q hq (.inr (hw.imp_right .inl)), hcs⟩
    rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    exact Nat.min_le_right _ _

/-! ## `lean_vm_core`'s steps -/

/-- **After `realloc`.** -/
theorem postR_go (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (h : FgIn size S R W cs m0) (hS : 80 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} {cs' : List (BitVec 64 × Nat)}
    (hA : At2 k m0 80 (AllocOut S R W m0 (LowStack S 80 m0)) NoH postR (PostQ size S R W m0 cs') g st (allocRel S R W m0)) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (FgRet size m0) 0 cs' st := by
  rw [AllocGo]
  refine At2.walkR allocRun hp hA ((h.own hS).cutIn (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostR rfl) ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (post_ret h hS hA hm hpc hc.1 (by decide +kernel) (by decide +kernel) (by decide +kernel))),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (post_ret h hS hA hm hpc hc.1 (by decide +kernel) (by decide +kernel) (by decide +kernel))),
    trivial⟩

/-- **After `malloc`.** -/
theorem postM_go (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (h : FgIn size S R W cs m0) (hS : 80 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} {cs' : List (BitVec 64 × Nat)}
    (hA : At2 k m0 80 (AllocOut S R W m0 (LowStack S 80 m0)) NoH postM (PostQ size S R W m0 cs') g st (allocRel S R W m0)) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (FgRet size m0) 0 cs' st := by
  rw [AllocGo]
  refine At2.walkR allocRun hp hA ((h.own hS).cutIn (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostM rfl) ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (post_ret h hS hA hm hpc hc.1 (by decide +kernel) (by decide +kernel) (by decide +kernel))),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (post_ret h hS hA hm hpc hc.1 (by decide +kernel) (by decide +kernel) (by decide +kernel))),
    trivial⟩

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_go (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) (h : FgIn size S R W cs m0) (hS : rt.budget + 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (AllocOut S R W m0 (LowStack S 80 m0)) NoH mal (MalQ size m0) g st (allocRel S R W m0)) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (FgRet size m0) 1 cs st := by
  have hO := h.own (F := 80) (by omega)
  refine .run (At2.walkR allocRun hp hA (hO.cutIn (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wMal rfl) ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inr ⟨?_, ?_⟩), trivial⟩)
  · exact (hO.ran (mid_regions hA) hA.wf frameRs_sizes hm (L := [(0, 0, 80)]) (by decide +kernel) (by decide)).2 cs
  · exact malloc_go (n := 0) h hS (by decide) hA hm hpc rfl rfl (by decide +kernel) (by decide +kernel) fun _ _ _ hA' ↦ postM_go hp h (by omega) hA'

end

/-- **Every copy of `finish_grow` in a claim**, for a copy that is `lean_vm_core`'s code with its labels renamed by `ρ`, at the symbol `ρ fgSym`, with
80 bytes of stack above the allocator's: one segment end, the call of `malloc` or of `realloc`. -/
theorem fg_alloc_relabel [Host] (ρ : Label → Label) {k : Nat} (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime}
    {S size : Nat} (hS : rt.budget + 80 ≤ S) {tb : BitVec 64} {stop : MachineState → Prop} :
    AllocFn rt S tb stop 1 (Kraken.label! (ρ fgSym)) (FgIn size S) fun m ↦ FgOut size (reg m .r8).toNat m := by
  intro R W cs m0 h
  rw [show Kraken.label! (ρ fgSym) = Host.addrOf k from hp.label (j := 0) rfl]
  have hS80 : 80 ≤ S := by omega
  have hO := h.own hS80
  have hA := h.entry_at (k := k) hS80 72
  have ran := fun {S' : SState} {st' : MachineState} (hm : Match ((fgEntry 80 72).envAt k (g0 80 m0) m0) S' st'.data)
      (hw : writesWithin S' [(0, 0, 80)] = true) ↦
    (hO.ran (entry_regions 80 72 m0) hA.wf frameRs_sizes hm hw (by decide)).2 cs
  refine .run (At2.walkR allocRun hp hA (hO.cutIn (entry_regions 80 72 m0) rfl _) (cuts := [82]) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wEntry rfl) ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling h.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr ⟨ran hm (by decide +kernel), mal_go hp h hS (mal_at (regs := midRegs) (words := frameWords) h hA hm hpc hc.2.2.1
      hc.2.2.2.1 (by decide +kernel) (by decide +kernel))⟩)
  · intro _ ⟨_, hc, _⟩
    exact (no_posix h.args hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    exact .done _ (.inr ⟨ran hm (by decide +kernel), realloc_go (n := 0) (regs := midRegs) (words := frameWords) h hS (by decide) hA hm hpc hc.2.1
      hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) fun _ _ _ hA' ↦ postR_go hp h hS80 hA'⟩)
  · intro _ ⟨_, hc, _⟩
    exact (no_posix h.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inr (err_go h hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)))

/-- **`finish_grow` of `lean_vm_core` in a claim.** -/
theorem fg_alloc [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S size : Nat} (hS : rt.budget + 80 ≤ S)
    {tb : BitVec 64} {stop : MachineState → Prop} :
    AllocFn rt S tb stop 1 (Kraken.label! fgSym) (FgIn size S) fun m ↦ FgOut size (reg m .r8).toNat m :=
  fg_alloc_relabel id (by rwa [map_relabel_id]) hS

/-- **`finish_grow` of the verifier in a claim.** -/
theorem fg_alloc_verifier [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k) {rt : Runtime}
    {S size : Nat} (hS : rt.budget + 80 ≤ S) {tb : BitVec 64} {stop : MachineState → Prop} :
    AllocFn rt S tb stop 1 (Kraken.label! verifierFgSym) (FgIn size S) fun m ↦ FgOut size (reg m .r8).toNat m := by
  rw [← verifier_copy.2]
  exact fg_alloc_relabel _ (verifier_copy.1 ▸ hp) hS

end

#guard_axioms fg_alloc
#guard_axioms fg_alloc_verifier

end ProverAsm.Runtime.X64.FinishGrow
