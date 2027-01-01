module

public import ProverAsm.Witness.X64.Tramp.Fc.Fixed
public import ProverAsm.Runtime.X64.AllocCut
public import ProverAsm.Runtime.X64.CallRule

/-!
# `from_committed`'s trampoline: its calls of `calloc`

The task loop allocates three blocks of `102400` bytes (the inputs, the state, `u`), each by
`calloc(102400, 1)` through its GOT slot, from a cut with the head's regions to the cut after the
call. `Ok.heapCall` is the claim at a call of the allocator, `back_ret` the cut after it, and `calloc_ret` that after `calloc`, for every state
that the call's return allows (`CallBack`, `CallocBack`): the runtime and the other claims may have changed all that is not the claim's own.

The blocks are no regions of the cuts: they are not the claim's own bytes at its entry, so they are outer memory.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A callee's stack and return address below the frame region** are on the claim's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m : MachineData} (hrsp : rspOf m = x.fr - 8#64) {p : BitVec 64}
    (hp : scratchRet m x.S' p) : scratchRet x.m0 x.S p := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hb := hx.big
  have hlt : x.rsp0.toNat < 2 ^ 64 := x.rsp0.isLt
  have hA : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hpl := p.isLt
  unfold scratchRet InRange at hp ⊢
  rw [hrsp, BitVec.toNat_sub, hA] at hp
  show (p - x.lo).toNat < x.S + 8
  rw [BitVec.toNat_sub, hlo]
  simp only [Ctx.rsp0] at *
  omega

/-- **The claim at a call into the allocator**, RSP at the frame region's base. -/
theorem Ok.heapCall (hx : Ok x) {st : MachineState} (hrsp : rspOf st.data = x.fr - 8#64)
    (hk : KeptOff x.Oth x.m0.dmem st.data.dmem) (hdf : st.data.df = false) : HeapCall x.rt x.S x.S' x.m0 st := by
  obtain ⟨h1, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hR : (rspOf st.data).toNat = x.fr.toNat - 8 := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hx.budget, ⟨by omega, by simp only [Ctx.rsp0] at *; omega, fun i hi ↦ ?_⟩, fun q hq ↦ hx.calleeRet hrsp hq,
    .of (by rw [hR]; omega) hdf⟩
  have hs := hx.calleeRet hrsp (inRange_ofNat hi (by have := hst.2.1; simp only [Ctx.rsp0] at *; omega))
  exact hk _ (hx.stackOff hs).1 (hx.stackMapped hs)

/-- The ghosts after a call with the one register result `(.rax, j)`: RAX after it, the others
as before. -/
theorem gC_rax {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j i : Nat} :
    gC σ [(.rax, j)] [] env d i = if i = j then d.regs.get64 .rax else (sv σ i).eval env := by
  unfold gC
  by_cases h : i = j
  · subst h; simp
  · simp only [List.find?, show (j == i) = false from by simp [Ne.symm h], h, ↓reduceIte]

/-- **The aliases and the frame's bound of a cut from the head on**, from the ghosts' meanings: its
first nine regions the head's, its aliases the closure's (`baseAliases`) and `al`, which hold. -/
theorem base_aliases_bounds (hx : Ok x) {B : Cut2} (hrs : B.rs.take 9 = rs9)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = baseAliases ++ al)
    (hbd : B.bounds = [frameAlign]) {g : Nat → BitVec 64} (hb : BaseG x g) {d : MachineData}
    (hal' : ∀ q ∈ al, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
    (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) := by
  obtain ⟨⟨f20, f21⟩, f26, -, -, -, -⟩ := hb
  have base : ∀ r, r < 9 → (B.envAt k g d).base r = g (rs9[r]!).1 := fun r hr ↦ by
    show (((B.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hrs]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hal, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · rw [base 5 (by decide)]; show g 26 = g 21; rw [f26, f21]
      · rw [base 6 (by decide)]; rfl
      · rw [base 7 (by decide)]; rfl
      · rw [base 8 (by decide)]; rfl
    · exact hal' q hq
  · rw [hbd, List.mem_singleton] at hq
    subst hq
    show (((B.envAt k g d).base 4 + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 31).toNat < 1
    rw [base 4 (by decide), show (rs9[4]!).1 = 20 from rfl, f20,
      show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
      show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hx.fr_toNat.1
    omega

/-- **The cut `B` after a call of the allocator** at the call leaf of a walk (`hm`) from a cut `A` whose regions' bytes are fixed
(`FixedByte`): `B`'s facts follow from what the claim knows at the return, the base ghosts kept (`he`). -/
theorem back_ret (hx : Ok x) {A B : Cut2} {σc : List (Nat × Sym)} {res : List (Reg64 × Nat)} {l : Label}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.Oth))
    (hfixA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      FixedByte x (b + BitVec.ofNat 64 i)) (hb : BaseG x g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hrsp : rspOf st1.data = x.fr - 8#64) {bs : List (BitVec 64 × Nat)}
    (hq : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st1 st2) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σc res [] A B 9 S lim [] [] = true) (hBrs : B.rs = rs9)
    (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    (he : ∀ i ≤ 28, gC σc res [] (A.envAt k g st.data) st2.data i = g i)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC σc res [] (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
        H' (gC σc res [] (A.envAt k g st.data) st2.data) a ∨ x.Out a ∨ Unm x.m0 a)
    (hP : P' (gC σc res [] (A.envAt k g st.data) st2.data) st2.data) :
    At2 k x.m0 48 x.Out H' B P' (gC σc res [] (A.envAt k g st.data) st2.data) st2 (rtRel x.Oth) := by
  have hb' : BaseG x (gC σc res [] (A.envAt k g st.data) st2.data) := by
    obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hb
    exact ⟨⟨(he 20 (by omega)).trans f20, (he 21 (by omega)).trans f21⟩, (he 26 (by omega)).trans f26,
      (he 22 (by omega)).trans f22, (he 23 (by omega)).trans f23, (he 24 (by omega)).trans f24,
      (he 28 (by omega)).trans f28⟩
  have hab := base_aliases_bounds (k := k) (d := st2.data) hx (by rw [hBrs]; rfl) hBal hBbd hb'
    (fun q hq ↦ by cases hq)
  refine At2.call_result (Qc := fun _ d ↦ d = st2.data)
    (Rc := fun q ↦ scratch st1.data x.S' q ∨ ¬ AllocRd x.S x.R x.W x.m0 bs q) hA hm rfl hok (hq.pc.trans hpc.2) hq.rsp rfl fun st3 h3 ↦ ?_
  rw [h3]
  exact ⟨hq.callEff (low := InRange x.lo (x.fr - 8#64 - x.lo).toNat) (fun q h ↦ (hx.callee_out hrsp h).2) (fun _ h ↦ h.elim)
      fun r b n hr i hi ↦ ⟨hx.fixed_rd (hfixA r b n hr i hi) bs, hx.fixed_callee (hfixA r b n hr i hi) hrsp⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by rw [hBrs]; decide), hab.1, hab.2, hcov, hP⟩

/-- **The cut after a call of `calloc`**, RAX the ghost `j`. -/
theorem calloc_ret (hx : Ok x) {A B : Cut2} {σc : List (Nat × Sym)}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.Oth))
    (hfixA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      FixedByte x (b + BitVec.ofNat 64 i)) (hb : BaseG x g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "calloc" B.i))
    (hrsp : rspOf st1.data = x.fr - 8#64) {bs bs' : List (BitVec 64 × Nat)}
    (hq : CallocBack x.S x.S' x.R x.W x.m0 bs bs' st1 st2) {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σc [(.rax, j)] [] A B 9 S lim [] [] = true) (hBrs : B.rs = rs9)
    (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    (hj : 28 < j) (hσ : ∀ i ≤ 28, σc.lookup i = none)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
        H' (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) a ∨ x.Out a ∨ Unm x.m0 a)
    (hP : P' (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) :
    At2 k x.m0 48 x.Out H' B P' (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2 (rtRel x.Oth) :=
  back_ret hx hA hfixA hb hm hpc hrsp hq.1 hok hBrs hBal hBbd (fun i hi ↦ by
    simp only [gC_rax, show i ≠ j by omega, ↓reduceIte, sv, hσ i hi, Option.getD_none]
    rfl) hcov hP

/-- **The finished blocks survive a call of the allocator.** -/
theorem Ok.extBack (hx : Ok x) {t : Nat} (ht : t ≤ x.stop) {bs : List (BitVec 64 × Nat)} {st1 st2 : MachineState}
    (hrsp : rspOf st1.data = x.fr - 8#64) (h : ExtDone x x.start t st1.data.dmem)
    (hq : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st1 st2) : ExtDone x x.start t st2.data.dmem := fun t' h1 h2 r hr i hi ↦ by
  have ht' : t' < x.written := by have := hx.inside; omega
  refine (h t' h1 h2 r hr i hi).of_agree fun j hj ↦ ?_
  have hin : x.Mine _ := hx.extWord_exts h1 (by omega) ht' hr hi hj
  exact hq.mem _ (.inr (.inl (hx.extW _ hin))) (fun hs ↦ (hx.mineOff hin).1 (hx.callee_out hrsp hs).1) id

end

end

end ProverAsm.Witness.X64.Tramp.Fc
