module

public import ProverAsm.Bus.X64.Balance.Start

/-!
# `leaf::prove_balance`: calls from a cut

What a call of `prove_balance` needs, for any cut whose region 0 is the frame (`(17, fsz + 72)`, RSP 8 into it), entered
from a state `m0` with `BalanceEntry`:

- `base17`: the frame's base is `fsz` below the entry's RSP; `call_rsp` a call leaf's RSP, the callee's entry;
- `frame_entry`, `frame_byte`: the frame's bytes are data memory at the entry, not the runtime's, not outer memory;
- `callee_stack`, `callee_out`, `callee_rtPre`: a callee entered at the frame's base with `Sr` bytes of stack: its stack
  is the function's, outer memory, and `RtPre` holds there for the runtime at `σ` (`RtAt`);
- `frame_lim`: the bytes a leaf writes to the frame below the return address are the entry's stack;
- `regs_off7`: the first seven regions of a cut are none of the runtime's and none of the callee's stack.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

theorem rsF_eq : rsF = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)] := by decide

theorem labsF_eq : labsF = [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4),
    (gotLabel "memset", 5), (gotLabel "syscall", 6)] := by decide

/-- A byte of a range is in no range apart from it. -/
theorem not_inRange_of_apart {b b' p : BitVec 64} {n n' : Nat} (hap : Apart b n b' n') (hnw : NoWrap b n)
    (hnw' : NoWrap b' n') (hp : InRange b' n' p) : ¬InRange b n p := fun hq => by
  rw [inRange_iff hnw] at hq
  rw [inRange_iff hnw'] at hp
  unfold Apart at hap
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The entry's runtime precondition. -/
theorem pre_rt (h : BalanceEntry rt S σ0 a m0) : RtPre (looseRt rt) S σ0 m0 := (pre_frame h).2.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (h : BalanceEntry rt S σ0 a m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 72 ≤ 2 ^ 64 :=
  ⟨(pre_rt h).1.1, (pre_frame h).2.2.2.1⟩

/-- **The frame's bytes**, from `fsz` below the entry's RSP to 72 above it: data memory at the entry, none of the
runtime's, none of the outer memory. -/
theorem frame_entry (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) {i : Nat} (hi : i < fsz + 72) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) ∧
      ∀ T pool wp sc, ¬Out σ0 S pool wp T sc a m0 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  have hx := (start_facts h hS).1 _ List.mem_cons_self
  exact ⟨hx.2.1 i hi, (hx.2.2 i hi).1, (hx.2.2 i hi).2⟩

/-- A callee's stack, entered `fsz` bytes below the entry's RSP with `Sr` bytes, is the function's, below the
frame's return slot. -/
theorem callee_stack (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratchRet d Sr p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - fsz + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet at hp ⊢
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem callee_out (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratch d Sr p) : Out σ0 S pool wp T sc a m0
      p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at hp
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack (RSP `fsz` below the entry's) is the function's stack below the frame. -/
theorem scratch_below (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratch d Sr p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - fsz := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hs : scratchRet d Sr p := by
    unfold scratch at hp; unfold scratchRet
    rw [hd] at hp ⊢
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
      rw [toNat_sub_ofNat (by omega), hf]
    rw [inRange_iff (by omega), h3] at hp ⊢
    omega
  refine ⟨(callee_stack h hSr hd hs).1, ?_⟩
  unfold scratch at hp
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  omega

/-- A byte of the entry's data memory, none of the runtime's then, is none of the runtime's at `σ`. -/
theorem entry_not_own {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (hn : ¬σ0.own p) : ¬σ.own p := fun ho => by
  rcases hrt.2.2 p ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A callee's runtime precondition**, entered `fsz` bytes below the entry's RSP with `Sr` bytes of stack. -/
theorem callee_rtPre (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hpre := pre_rt h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun p hp ho => ?_, hrt.got, fun l hl i hi hs => hpre.2.2.2.2.2 l hl i hi (callee_stack h hSr hd hs).1⟩
  · obtain ⟨j, hj⟩ : ∃ j, j = S - fsz - Sr + i := ⟨_, rfl⟩
    have hj8 : j < S + 8 := by omega
    have hin : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j) := by
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
        toNat_sub_ofNat hS0]
      omega
    have := hk.getRt (hpre.2.2.2.1 _ hin) (hpre.1.2.2 j hj8)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), hf]; omega), toNat_sub_ofNat (by omega), hf]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack h hSr hd hp
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := p) (n := S + 8)
      (by rw [toNat_sub_ofNat hS0]; omega) (by rw [toNat_sub_ofNat hS0]; omega)
    exact entry_not_own hrt (hpre.1.2.2 i hi) (hpre.2.2.2.1 _ (by
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
        toNat_sub_ofNat hS0]
      omega)) ho

/-- A byte of a range off the entry's stack is not on it. -/
theorem offStack_not_ret (h : BalanceEntry rt S σ0 a m0) {b : BitVec 64} {n : Nat}
    (ho : OffStack m0 S b n) {i : Nat} (hi : i < n) : ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hnw := ho.1
  have h2 := ho.2
  unfold NoWrap at hnw
  unfold Apart at h2
  rw [toNat_sub_ofNat hS0] at h2
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte on the entry's stack or its return address: data memory then, none of the runtime's. -/
theorem ret_entry (h : BalanceEntry rt S σ0 a m0) {x : BitVec 64} (hx : scratchRet m0 S x) :
    (m0.dmem.get? x).isSome ∧ ¬σ0.own x := by
  have hrt := pre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts h
  refine ⟨?_, hrt.2.2.2.1 x hx⟩
  unfold scratchRet at hx
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hx
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := x) (n := S + 8)
    (by rw [toNat_sub_ofNat hS0]; omega) (by rw [toNat_sub_ofNat hS0]; omega)
  exact hrt.1.2.2 i hi

/-- **A frame byte below the return address**: data memory at the entry, none of the runtime's, on the entry's
stack. -/
theorem frame_byte (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o)).isSome ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) ∧
      scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  obtain ⟨hm, hn, -⟩ := frame_entry h hS (i := o) (by omega)
  refine ⟨hm, hn, ?_⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **The frame's base**: `fsz` below the entry's RSP. -/
theorem base17 (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st rel) : g 17 =
    rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- Region 0 of a cut whose first region is the frame. -/
theorem region0 (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st rel) (h0 : c.rs[0]? =
    some (17, fsz + 72)) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0, Option.map_some, base17 hA]

/-- **A call leaf's RSP** (the return slot, offset 0 of the frame): the callee's entry, `fsz` below the entry's. -/
theorem call_rsp (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st rel) (h0 : c.rs[0]? =
    some (17, fsz + 72))
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) (hr : Sy.reg .rsp = some (.ptr 0 0)) :
    rspOf d = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [show rspOf d = _ from hm.regs .rsp _ hr]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (region0 hA h0)]
  exact BitVec.add_zero _

/-- **A byte of the frame's range below the return address** (`(0, 0, fsz)` of a cut whose region 0 is the frame) is
the entry's stack and none of the runtime's at the entry. -/
theorem frame_lim {rt : Runtime}
    {a : BalanceArgs} (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st rel) (h0 : c.rs[0]? = some (17, fsz + 72))
      {d : MachineData}
    {p : BitVec 64} (hp : InLim (c.envAt k g d) [(0, 0, fsz)] p) :
    scratchRet m0 S p ∧ (m0.dmem.get? p).isSome ∧ ¬σ0.own p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  simp only [List.mem_singleton] at hq
  subst hq
  rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  simp only at h1 h2
  rw [hf] at h1 h2
  have he := eq_add_dist (b := rspOf m0 - BitVec.ofNat 64 fsz) (p := p) (by rw [hf]; omega)
  rw [hf] at he
  obtain ⟨hm, hn, -⟩ := frame_entry h hS (i := p.toNat - ((rspOf m0).toNat - fsz)) (by omega)
  rw [← he] at hm hn
  refine ⟨?_, hm, hn⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A cut's first seven regions are the start's**, when its regions begin with `rsF` and its labels are
`labsF`: the frame's base is fixed, the result's is the entry's RDI, the GOT slots' their labels. -/
theorem regions_rsF (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st rel) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF) {r : Nat} (hr : r < 7) :
    (c.regions g)[r]? = (startRegions m0)[r]? := by
  have hlab : ∀ l j, labsF.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show c.labels.lookup l = _; rw [hl]; exact h)
  have hreg : ∀ j < 7, (c.regions g)[j]? = rsF[j]?.map fun p => (g p.1, p.2) := fun j hj => by
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by rw [rsF_eq]; simp; omega)]
  have hbase : ∀ j < 7, ∀ q, rsF[j]? = some q → (c.envAt k g st.data).base j = g q.1 := fun j hj q hq => by
    show ((c.regions g)[j]?.map (·.1)).getD 0 = _
    rw [hreg j hj, hq]
    rfl
  rw [hreg r hr]
  rw [rsF_eq] at hbase ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · show some (g 17, fsz + 72) = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)
    rw [base17 hA]
  · show some (g 5, 120) = some (reg m0 .rdi, 120)
    rw [show g 5 = g Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
  · show some (g 18, 8) = _
    rw [show g 18 = _ from (hbase 2 (by decide) (18, 8) rfl).symm.trans (hlab (gotLabel "malloc") 2 rfl)]
    rfl
  · show some (g 19, 8) = _
    rw [show g 19 = _ from (hbase 3 (by decide) (19, 8) rfl).symm.trans (hlab (gotLabel "free") 3 rfl)]
    rfl
  · show some (g 20, 8) = _
    rw [show g 20 = _ from (hbase 4 (by decide) (20, 8) rfl).symm.trans (hlab (gotLabel "memcpy") 4 rfl)]
    rfl
  · show some (g 21, 8) = _
    rw [show g 21 = _ from (hbase 5 (by decide) (21, 8) rfl).symm.trans (hlab (gotLabel "memset") 5 rfl)]
    rfl
  · show some (g 22, 8) = _
    rw [show g 22 = _ from (hbase 6 (by decide) (22, 8) rfl).symm.trans (hlab (gotLabel "syscall") 6 rfl)]
    rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A cut's regions at a call**, the start's (its first seven): none of the runtime's at `σ`, none on the callee's
stack. -/
theorem regs_off7 {rel : Option (BitVec 64 → Prop)} (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st rel)
    {rest : List (Nat × Nat)} (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF) {σ : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) :
    ∀ r < 7, ∀ (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d Sr (b + BitVec.ofNat 64 i)) := by
  intro r hr7 b n hr i hi hc
  have hrA : (A.regions g)[r]? = some (b, n) := hr
  have hr' : (startRegions m0)[r]? = some (b, n) := by
    rw [← regions_rsF hA hrs hlab hr7]; exact hrA
  obtain ⟨hno, hst⟩ := start_regions_ok h hS r b n hr' i hi
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr')
  rcases hc with ho | hsc
  · exact entry_not_own hrt (hx.2.1 i hi) hno ho
  · obtain ⟨hs, hlt⟩ := scratch_below h hSr hd hsc
    rcases hst with rfl | hst
    · simp only [startRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      obtain ⟨hS0, hS1⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs

end

end

end ProverAsm.Bus.X64.Balance
