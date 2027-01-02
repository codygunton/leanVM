module

public import ProverAsm.Bus.X64.VFold.EnvObjs
public import ProverAsm.Bus.X64.Products.Closure.KitWrites

/-!
# `vertical::fold`'s task: the local area

`andq $-64, %rsp; subq $8768, %rsp` (in three steps, with stack probes): a 64-aligned local area
below the frame (`LocOk`), new at `f`, and the callees' return slot below it. What every cut from
`f` on carries (`Base`): memory as at the entry outside the stack and the regions the task writes
(`Mem`), the direction flag clear, the local area, and the environment's words as ghosts (`envG`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Commit.X64 ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

@[expose] public section

/-- The memory the task may change: the stack below the entry's RSP and the regions it writes. -/
def W (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ InRegions (outs inputs dst i m0) a

/-- Memory as at the entry outside `W`. -/
def Mem (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData)
    (d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (W S inputs dst i m0)

/-- The task's stack: the `S` bytes below the entry's RSP. -/
def Stk (m0 : MachineData) (S : Nat) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat

/-- The local area's base: 64-aligned, its 8768 bytes below the frame's 48, at most 63 bytes
lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 8816 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 8879

/-- The ghost of the environment's word `j` (`Cuts.envRs`). -/
def envG (j : Nat) : Nat := if j = 0 then 25 else 26 + j

/-- What every cut from `f` on carries: memory as at the entry outside `W`, the direction flag
clear, the local area at ghost 23 and the return slot 8 below it (ghost 24). -/
structure Base [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  mem : Mem S inputs dst i m0 d
  df : d.df = false
  loc : LocOk m0 (g 23)
  ret : g 24 = g 23 - BitVec.ofNat 64 8

/-- At `f` and `ft`: `Base`, and the environment's words as ghosts. -/
structure Penv [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Base S inputs dst i m0 g d where
  env : ∀ j < 7, g (envG j) = envW m0 j

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- The realigned RSP less 8768 is a local area's base. -/
theorem locOk_realign (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) :
    LocOk m0 (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 8768) := by
  have := stack_facts hpre
  have ha := ProverAsm.Bus.X64.ProductsInto.and_neg64 (rspOf m0 - BitVec.ofNat 64 48)
  rw [rsp_sub_toNat hpre (by omega)] at ha
  unfold LocOk
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [ha]; omega), ha]
  omega

/-- The local area and the return slot: on the stack below the frame. -/
theorem loc_range (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {l : BitVec 64}
    (hl : LocOk m0 l) :
    (rspOf m0).toNat - S ≤ l.toNat - 8 ∧ l.toNat + 8768 ≤ (rspOf m0).toNat - 48 ∧ 8 ≤ l.toNat := by
  have := stack_facts hpre
  obtain ⟨_, h2, h3⟩ := hl
  omega

/-- A range apart from the stack is apart from each range on it. -/
theorem apart_on_stack (hpre : VFoldPre rt S inputs r eq dst i inp m0) {b c : BitVec 64} {n n' : Nat}
    (hap : Apart c n' (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) : Apart b n c n' := by
  unfold Apart at hap ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hap
  have := stack_facts hpre
  omega

/-- A range of the stack below the frame: data memory, not wrapping, apart from the frame, outer
memory. -/
theorem stack_fresh (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      ∀ j < n, Out S m0 (b + BitVec.ofNat 64 j) := by
  have := stack_facts hpre
  have hs := (pre_parts hpre).2.1
  have h48 := rsp_sub_toNat hpre hS
  refine ⟨fun j hj => hk _ ?_, by unfold NoWrap; omega, by unfold Apart; rw [h48]; omega, fun j hj => ?_⟩
  · have e : b + BitVec.ofNat 64 j =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hpre le_rfl]; omega),
        rsp_sub_toNat hpre le_rfl]
      omega
    rw [e]
    exact hs.2.2 _ (by omega)
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega)]; omega

/-- A range of the stack below the entry's RSP is `W`. -/
theorem w_of_stack (hpre : VFoldPre rt S inputs r eq dst i inp m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) : W S inputs dst i m0 a := by
  have := stack_facts hpre
  refine .inl ?_
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega


/-- **A leaf keeps `Mem`** when its writes are in `W`. -/
theorem mem_leaf {env : Env} {Sy : SState} {d d' : MachineData} (hM : Mem S inputs dst i m0 d)
    (h0 : env.mem0 = d.dmem) (hm : Match env Sy d') (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin Sy lim = true)
    (hW : ∀ a, InLim env lim a → W S inputs dst i m0 a) : Mem S inputs dst i m0 d' := by
  have := hm.sameOutside_within hwf hlim
  rw [h0] at this
  exact (hM.trans this).mono fun a h => h.elim id (hW a)

/-! ## The bytes the task reads -/

omit [Host] in
/-- Part of an object within the bytes the task reads. -/
theorem within_sub {a : BitVec 64} {n o n' : Nat} (h : Within inp a n) (hle : o + n' ≤ n) :
    Within inp (off a o) n' := fun j hj => by
  show inp (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j)
  rw [addr_add]
  exact h _ (by omega)

/-- **A byte the task reads is as at the entry**, wherever `Mem` holds. -/
theorem byte_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {d : MachineData}
    (hM : Mem S inputs dst i m0 d) {p : BitVec 64} (h : inp p) : d.dmem.get? p = m0.dmem.get? p := by
  obtain ⟨h1, -, h3⟩ := inp_off hpre hS h
  refine hM p fun hw => hw.elim (fun hs => h1 ?_) h3
  unfold scratch InRange at hs
  unfold scratchRet InRange
  omega

/-- A `usize` the task reads, wherever `Mem` holds. -/
theorem usize_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {d : MachineData}
    (hM : Mem S inputs dst i m0 d) {a : BitVec 64} {n : Nat} (hu : UsizeAt m0.dmem a n)
    (hw : Within inp a 8) : UsizeAt d.dmem a n :=
  ProverAsm.Bus.X64.UsizeAt.of_eq hu fun t ht => byte_now hpre hS hM (hw t ht)

/-- The environment block's words, `usize`s. -/
theorem env_usize (hpre : VFoldPre rt S inputs r eq dst i inp m0) {j : Nat} (hj : j < 7) :
    UsizeAt m0.dmem (off (reg m0 .rsi) (8 * j)) (envW m0 j).toNat := by
  obtain ⟨tv, e, n, o, i', x, q, tp, h0, h1, h2, h3, h4, h5, h6, -⟩ := env_m0 hpre
  have hw : ∀ {j : Nat} {b : BitVec 64}, PtrAt m0.dmem (off (reg m0 .rsi) (8 * j)) b →
      UsizeAt m0.dmem (off (reg m0 .rsi) (8 * j)) (envW m0 j).toNat := fun h => by
    rw [envW, word_of_usizeAt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact h
  match j, hj with
  | 0, _ => exact hw (by rw [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]; exact h0)
  | 1, _ => exact hw h1
  | 2, _ => exact hw h2
  | 3, _ => exact hw h3
  | 4, _ => exact hw h4
  | 5, _ => exact hw h5
  | 6, _ => exact hw h6

/-- **An environment's load of the env block's word `j`**, wherever `Mem` holds. -/
theorem load_envW (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) (hb2 : env.base 2 = reg m0 .rsi) {j : Nat}
    (hj : j < 7) : env.load 2 (8 * j) 8 = envW m0 j := by
  obtain ⟨-, -, hw⟩ := envblk_facts hpre
  have hu := usize_now hpre hS hM (env_usize hpre hj) (within_sub hw (by omega))
  rw [load_usize (by rw [hb2, h0]; exact hu), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The environment's words as its objects' bases** (`envAl`), at a cut that holds them. -/
theorem envAl_ok {k : Nat} (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {c : Cut2}
    (hc : c.rs.take 17 = baseRs ++ envRs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Penv S inputs dst i m0 g d) (h4 : g 4 = reg m0 .rsi) :
    ∀ q ∈ envAl, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have e : ∀ r < 17, (c.envAt k g d).base r = g ((baseRs ++ envRs)[r]?.getD (0, 0)).1 := fun r hr => by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc, List.getElem?_eq_getElem (by simp [baseRs, envRs]; omega)]
    rfl
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  have hbj : (c.envAt k g d).base (10 + j) = envW m0 j := by
    rw [e _ (by omega), ← hB.env j hj]
    interval_cases j <;> rfl
  show (c.envAt k g d).load 2 (8 * j) 8 = _
  rw [load_envW hpre hS hB.mem rfl ((e 2 (by decide)).trans h4) hj, hbj,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- Part of an object: not wrapping, data memory, within the bytes the task reads. -/
theorem obj_sub {d : DataMem} {a : BitVec 64} {n o n' : Nat} (h : NoWrap a n ∧ Mapped d a n ∧ Within inp a n)
    (hle : o + n' ≤ n) (hn' : 0 < n') :
    NoWrap (off a o) n' ∧ Mapped d (off a o) n' ∧ Within inp (off a o) n' := by
  obtain ⟨hnw, hm, hw⟩ := h
  unfold NoWrap at hnw
  refine ⟨?_, fun j hj => ?_, within_sub hw hle⟩
  · unfold NoWrap off; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [off, addr_add]; exact hm _ (by omega)

/-- **A read-only object new at a cut from `f` on**: data memory now, not wrapping, apart from the
frame, the result, the local area and the return slot, not outer memory. -/
theorem ro_new (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {l b : BitVec 64} {n : Nat} (hl : LocOk m0 l)
    (h : NoWrap b n ∧ Mapped m0.dmem b n ∧ Within inp b n) (hn : 0 < n) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rdi) 288 ∧ Apart b n l 8768 ∧ Apart b n (l - BitVec.ofNat 64 8) 8 ∧
      ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j) := by
  obtain ⟨hnw, hm, hw⟩ := h
  obtain ⟨hst, hout, hno⟩ := within_off hpre (by omega) hw hnw hn
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  exact ⟨fun j hj => hk _ (hm j hj), hnw,
    (apart_on_stack hpre hst (by rw [h48]; omega) (by rw [h48]; omega)).symm,
    hout _ (List.mem_cons_self ..) (res_facts hpre).1 (show 0 < 288 by decide),
    (apart_on_stack hpre hst (by omega) (by omega)).symm,
    (apart_on_stack hpre hst (by rw [l8]; omega) (by rw [l8]; omega)).symm, hno⟩

end

/-! ## The cuts from `f` on -/

/-- The ranges every cut from `f` on may have written: the frame's pushes, the local area. -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 48), (8, 0, 8768)]

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- The base regions of a cut from `f` on. -/
theorem regions_base {c : Cut2} (hc : c.rs.take 10 = baseRs) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).regions[0]? = some (g 17, 56) ∧ (c.envAt k g d).regions[6]? = some (g 21, 32) ∧
      (c.envAt k g d).regions[8]? = some (g 23, 8768) ∧ (c.envAt k g d).regions[9]? = some (g 24, 8) := by
  have e : ∀ r < 10, (c.envAt k g d).regions[r]? = (baseRs.map fun p => (g p.1, p.2))[r]? := by
    intro r hr
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, ← hc, List.getElem?_map, List.getElem?_take_of_lt hr]
  exact ⟨e 0 (by decide), e 6 (by decide), e 8 (by decide), e 9 (by decide)⟩

/-- **The writes of a walk from a cut from `f` on**, in its dirty ranges, are `W`. -/
theorem stk_dirty (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (hl : LocOk m0 (g 23))
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) dirtyB a) : Stk m0 S a := by
  obtain ⟨h0, -, h8, -⟩ := regions_base (k := k) hc g d
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hf.base_eq
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [dirtyB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only at hb h1 h2
  · rw [h0] at hb; cases hb
    rw [h17, h48] at h1 h2
    exact ⟨by omega, by omega⟩
  · rw [h8] at hb; cases hb
    exact ⟨by omega, by omega⟩

theorem W_dirty (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (hl : LocOk m0 (g 23))
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) dirtyB a) : W S inputs dst i m0 a :=
  have h := stk_dirty hpre hS hc hf hl h
  w_of_stack hpre h.1 h.2

/-- **A leaf's memory off the task's stack** is as at its cut. -/
theorem stk_leaf (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 Out' H c P g st) (hl : LocOk m0 (g 23))
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy dirtyB = true) :
    ∀ a, ¬Stk m0 S a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
  (hm.sameOutside_within hA.wf hlim) a fun h => ha (stk_dirty hpre hS hc hA.fixed hl h)

/-- **A leaf of a walk from a cut from `f` on keeps `Mem`.** -/
theorem mem_dirty (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 Out' H c P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy dirtyB = true) :
    Mem S inputs dst i m0 st'.data :=
  mem_leaf hB.mem rfl hm hA.wf hlim fun _ h => W_dirty hpre hS hc hA.fixed hB.loc h

/-- The return slot's alias. -/
theorem alias_ret {c : Cut2} (hc : c.rs.take 10 = baseRs) {g : Nat → BitVec 64}
    (h24 : g 24 = g 23 - BitVec.ofNat 64 8) (d : MachineData) :
    (Sym.ptr 8 (-8)).eval (c.envAt k g d) = (c.envAt k g d).base 9 + BitVec.ofInt 64 0 := by
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) hc g d
  show (c.envAt k g d).base 8 + BitVec.ofInt 64 (-8) = _
  rw [Env.base_eq h8, Env.base_eq h9, h24, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide,
    BitVec.sub_eq_add_neg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- `.LCPI400_1`'s address, 32-aligned. -/
theorem lcpi1_align (hpre : VFoldPre rt S inputs r eq dst i inp m0) :
    (Kraken.label! ".LCPI400_1").toBitVec.toNat % 32 = 0 := by
  have h := (const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles))
    (by simp [consts])).2.2.2.2.2
  dsimp only at h
  rwa [show tableAlign ".LCPI400_1" = 32 by decide] at h

/-- **The local area's and `.LCPI400_1`'s alignment.** -/
theorem alignB_ok (hpre : VFoldPre rt S inputs r eq dst i inp m0) {c : Cut2} (hc : c.rs.take 10 = baseRs)
    {g : Nat → BitVec 64} (hl : LocOk m0 (g 23)) (h21 : g 21 = (Kraken.label! ".LCPI400_1").toBitVec)
    (d : MachineData) : ∀ q ∈ alignB, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨-, h6, h8, -⟩ := regions_base (k := k) hc g d
  have htal := lcpi1_align hpre
  have hal : ∀ (r : Nat) (b : BitVec 64) (sz n : Nat), (c.envAt k g d).regions[r]? = some (b, sz) →
      b.toNat % 2 ^ n = 0 → n ≤ 6 →
      ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (c.envAt k g d)).toNat < 1 :=
    fun r b sz n hb hbn hn => by
      show (BinOp.apply .and .W64 ((c.envAt k g d).base r + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
      rw [Env.base_eq hb]
      simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  obtain ⟨hl64, -, -⟩ := hl
  intro q hq
  simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hal 8 _ _ 6 h8 hl64 le_rfl
  · exact hal 8 _ _ 5 h8 (by omega) (by omega)
  · exact hal 8 _ _ 4 h8 (by omega) (by omega)
  · exact hal 6 _ _ 5 h6 (by rw [h21]; exact htal) (by omega)
  · exact hal 6 _ _ 4 h6 (by rw [h21]; omega) (by omega)

/-- `.LCPI400_1`'s base ghost, at a cut from `f` on. -/
theorem g21_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 48 Out' H c P g st) (hc : c.rs.take 10 = baseRs)
    (hlab : c.S.labels.lookup ".LCPI400_1" = some 6) : g 21 = (Kraken.label! ".LCPI400_1").toBitVec := by
  obtain ⟨-, h6, -, -⟩ := regions_base (k := k) hc g st.data
  rw [← Env.base_eq h6]
  exact hA.m.labels _ _ hlab

end

/-- **What a walk of the task writes**: the frame, the messages, the local area, the callees' return slot and the regions `ex`. -/
theorem wr_at [Host] {S : Nat} {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64} {i : Nat} {m0 : MachineData} {C : WConf}
    [WIn C (TaskW S (outs inputs dst i m0) m0)] (hst : StackOk m0 S) (hS : 8888 ≤ S) {g : Nat → BitVec 64} {d : MachineData}
    (hf : Fixed m0 48 g) (hB : Base S inputs dst i m0 g d) {A : Cut2} (ex : List (Nat × Nat) := [])
    (h : wrIn A.toCut ([(17, 56), (5, 288), (23, 8768), (24, 8)] ++ ex) = true := by decide)
    (hx : ∀ p ∈ ex, ∀ i < p.2, C.Wr (g p.1 + BitVec.ofNat 64 i) := by exact fun _ h => nomatch h) : A.toCut.WIn C.Wr g := by
  have h1 := hst.1
  have h2 := hst.2.1
  obtain ⟨-, h3, h4⟩ := id hB.loc
  have t24 : (g 24).toNat = (g 23).toNat - 8 := by rw [hB.ret, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  refine wIn_of h fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact wIn_frame (outs := outs inputs dst i m0) hf (show 48 ≤ S by omega)
    · show ∀ j < 288, C.Wr (g 5 + BitVec.ofNat 64 j)
      rw [show g 5 = reg m0 .rdi from hf.regs .rdi]
      exact wIn_out (m0 := m0) (S := S) (outs := outs inputs dst i m0) List.mem_cons_self
    · exact fun j hj => Products.Closure.wIn_rng (b := g 23) (n := 8768) (S := S) (outs := outs inputs dst i m0) hst (by omega) (by omega) (inRange_base_add hj)
    · exact fun j hj => Products.Closure.wIn_rng (b := g 24) (n := 8) (S := S) (outs := outs inputs dst i m0) hst (by omega) (by omega) (inRange_base_add hj)
  · exact hx p hp

end

end ProverAsm.Bus.X64.VFold
