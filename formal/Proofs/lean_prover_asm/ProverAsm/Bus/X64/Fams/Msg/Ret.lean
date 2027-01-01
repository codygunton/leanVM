module

public import ProverAsm.Bus.X64.Fams.Msg.Copy
public import ProverAsm.Bus.X64.Fams.Msg.Call
public import ProverAsm.Bus.X64.Fams.Msg.Link
public import ProverAsm.Bus.X64.Fams.Msg.Runs
public import ProverAsm.Bus.X64.Rms.Final
public import ProverAsm.Bus.X64.FoldWindow.Copy

/-!
# `fold_and_message_scalar`'s task: the message stored, the rows copied, the return

From the final store (`f1243`, the totals the message `M`): the message stored to RDI, then the task's
`L` bytes of rows from the stage to the output at `o = famsOut …` in three parts, as `fold_scalar`'s
window's slot: `memcpy` of the head (`hdB`, the bytes to the output's next 64-byte boundary, at most
`L`), a loop of 64-byte streaming stores while they fit (`c1286`), `memcpy` of the rest; then the
return (`c1306`). Along the copy (`CP`) the message is at RDI and the output's first `c` bytes of the
rows are the stage's; the outer memory is the stack below the frame and the task's rows (`AtC`).

`f1243_ret`: from the final store, the contract's return with the message at RDI and the task's rows
(`famsRows`) at the output. The rows' length check holds, as the task has a row (`first_le`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup gOf_low edgeOk2_low minS_eval gap_toNat m64_toNat
  and56 or_add esAt_copied esAt_keep add_toNat region_rs and64')
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)
open ProverAsm.Bus.X64.Rms (QF keeps keeps_eval msgAt_of_store)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The head: the rows' bytes to the output's next 64-byte boundary, at most the rows'. -/
def hdB (o : BitVec 64 × Nat) : Nat := min o.2 ((64 - o.1.toNat % 64) % 64)

/-- **Along the copy**: the message `M` at RDI, the output's first `c` bytes of the rows the stage's. -/
def CP (o : BitVec 64 × Nat) (M : Msg) (m0 : MachineData) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  MsgAt d.dmem (reg m0 .rdi) M ∧ Copied d.dmem d.dmem o.1 (stg g) c ∧ c ≤ o.2

/-- After the head's `memcpy` (`c1275`): RBX the rows' address (ghost 70), R13 plus RBP the same (72,
71), R15 the head's bytes (74), R14 the bytes after it (73). -/
def Q75 (o : BitVec 64 × Nat) (M : Msg) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CP o M m0 (hdB o) g d ∧ g 70 = o.1 ∧ g 72 + g 71 = o.1 ∧ (g 74).toNat = hdB o ∧ (g 73).toNat = o.2 - hdB o

/-- The loop (`c1286`) at offset `g 75`: the head and `g 75` more bytes copied, 64 more left to the
loop's end (`g 76`, the bytes after the head rounded down to 64); the destination's 64 bytes at the
offset (region 17, ghost 107) and the stage's (region 18, ghost 108) as the registers address them. -/
def Q86 (o : BitVec 64 × Nat) (M : Msg) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CP o M m0 (hdB o + (g 75).toNat) g d ∧ g 70 = o.1 ∧ (g 74).toNat = hdB o ∧ (g 73).toNat = o.2 - hdB o ∧
    (g 76).toNat = (o.2 - hdB o) - (o.2 - hdB o) % 64 ∧ (g 75).toNat % 64 = 0 ∧ (g 75).toNat + 64 ≤ (g 76).toNat ∧
    g 77 = o.1 + BitVec.ofNat 64 (hdB o) ∧ g 79 = g 77 + 32#64 ∧ g 78 = stg g + BitVec.ofNat 64 (hdB o) + 32#64 ∧
    g 107 = g 77 + g 75 ∧ g 108 + 32#64 = g 78 + g 75

/-- At the rest's `memcpy` (`c1296`): the head and the loop's bytes copied. -/
def Q96 (o : BitVec 64 × Nat) (M : Msg) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CP o M m0 (hdB o + (g 76).toNat) g d ∧ g 70 = o.1 ∧ (g 74).toNat = hdB o ∧ (g 73).toNat = o.2 - hdB o ∧
    (g 76).toNat = (o.2 - hdB o) - (o.2 - hdB o) % 64

end

/-! ## The arithmetic -/

public section

theorem mul4 (x : BitVec 64) : BinOp.apply .mul .W64 x 4#64 = x * 4#64 := by
  simp [BinOp.apply, low, ext]

/-- The head is at most the rows' bytes, below 64, a multiple of 8 from an 8-aligned output. -/
theorem hdB_le (o : BitVec 64 × Nat) : hdB o ≤ o.2 ∧ hdB o < 64 := by unfold hdB; omega

theorem hdB_8 {o : BitVec 64 × Nat} (h1 : o.1.toNat % 8 = 0) (h2 : o.2 % 8 = 0) : hdB o % 8 = 0 := by
  unfold hdB; omega

/-- Past the head, 64 bytes or more left: the head ends at a 64-byte boundary. -/
theorem hdB_al {o : BitVec 64 × Nat} (h : hdB o + 64 ≤ o.2) : (o.1.toNat + hdB o) % 64 = 0 := by
  unfold hdB at *; omega

/-- The rows' count, as the code computes it, when the length check passed: the rows' end from the
task's first row, at most 32 rows. -/
theorem nrows_ok [Kraken.Labels] {env : Env} {a i : Nat} (h33 : (env.vars 33).toNat = a) (h3 : (env.vars 3).toNat = i)
    (ha : a < 2 ^ 61) (hi : 32 * i < 2 ^ 61)
    (hc : (BinOp.apply .mul .W64 (nRows.eval env) (BitVec.ofNat 64 4)).toNat < 129) :
    32 * i ≤ a ∧ a - 32 * i ≤ 32 ∧ (nRows.eval env).toNat = a - 32 * i := by
  have e5 : (BinOp.apply .shl .W64 (env.vars 3) 5#64).toNat = 32 * i := by
    rw [shl5, shl5_toNat _ (by omega), h3]
  have es : (nRows.eval env).toNat = (2 ^ 64 - 32 * i + a) % 2 ^ 64 := by
    show (BinOp.apply .sub .W64 (env.vars 33) (BinOp.apply .shl .W64 (env.vars 3) 5#64)).toNat = _
    rw [sub64, BitVec.toNat_sub, e5, h33]
  rw [show BitVec.ofNat 64 4 = 4#64 from rfl, mul4, BitVec.toNat_mul, es] at hc
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hc
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The published rows' length check holds. -/
theorem nrows_lt [Kraken.Labels] {env : Env} {a i : Nat} (h33 : (env.vars 33).toNat = a) (h3 : (env.vars 3).toNat = i)
    (hi : 32 * i < 2 ^ 61) (h1 : 32 * i ≤ a) (h2 : a ≤ 32 * i + 32) :
    (BinOp.apply .mul .W64 (nRows.eval env) (BitVec.ofNat 64 4)).toNat < 129 := by
  have e5 : (BinOp.apply .shl .W64 (env.vars 3) 5#64).toNat = 32 * i := by
    rw [shl5, shl5_toNat _ (by omega), h3]
  have es : (nRows.eval env).toNat = (2 ^ 64 - 32 * i + a) % 2 ^ 64 := by
    show (BinOp.apply .sub .W64 (env.vars 33) (BinOp.apply .shl .W64 (env.vars 3) 5#64)).toNat = _
    rw [sub64, BitVec.toNat_sub, e5, h33]
  rw [show BitVec.ofNat 64 4 = 4#64 from rfl, mul4, BitVec.toNat_mul, es]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end

public section
variable [Host] {rt : Runtime} {S Sm pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

set_option hygiene false in
local notation "Fo" => famsOut dst r eq values rows pairs identity identityPairs index

set_option hygiene false in
local notation "Os" => outs pairs rows identity values r identityPairs eq dst index m0

/-! ## The ranges -/

/-- The message, the task's rows and the stack: not wrapping, apart. -/
theorem copy_facts (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64 ∧ Fo.1.toNat + Fo.2 ≤ 2 ^ 64 ∧ Apart (reg m0 .rdi) 96 Fo.1 Fo.2 ∧
      (Fo.1.toNat + Fo.2 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ Fo.1.toNat) ∧
      ((reg m0 .rdi).toNat + 96 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat) ∧
      S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  have hst := TaskPre.stack hpre.1
  have hS0 := TaskPre.rsp_sub_toNat hpre.1 (le_refl S)
  have h0 := (hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
  have h1 := (hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2
  have hp := (List.pairwise_cons.mp hpre.1.2.2.2.2.2.2.2.1).1 _ (List.mem_singleton_self _)
  obtain ⟨n0, a0⟩ := h0
  obtain ⟨n1, a1⟩ := h1
  unfold NoWrap at n0 n1
  unfold Apart at a0 a1
  dsimp only at n0 n1 a0 a1
  rw [hS0] at a0 a1
  obtain ⟨hs1, hs2⟩ := hst
  exact ⟨n0, n1, hp, by omega, by omega, hs1, hs2⟩

/-- The task's rows' bytes: 96 per row from the task's first row to the rows' end. -/
theorem fo2 (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {g : Nat → BitVec 64}
    (tq : TQ pairs rows index m0 g) : Fo.2 = 96 * ((g 33).toNat - 32 * index) := by
  have h33 := tq.2.1
  simp only [LayerState.pairsPerTask] at h33
  show 24 * (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index).1.size = _
  rw [← Array.length_toList, famsRows hpre.2.2.2.2.1 eq pairs rows index, List.length_map, List.length_range, h33]
  omega

omit [Host] in
/-- A change of memory only past the message, the rows' first `c` bytes and the stage keeps `CP`. -/
theorem CP.keep {o : BitVec 64 × Nat} {M : Msg} {c : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : CP o M m0 c g d) (h22 : g' 22 = g 22) (hnw : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64)
    (hno : o.1.toNat + o.2 ≤ 2 ^ 64) (hns : (stg g).toNat + o.2 < 2 ^ 64)
    (hk : ∀ a, ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 96) ∨
      (o.1.toNat ≤ a.toNat ∧ a.toNat < o.1.toNat + c) ∨ ((stg g).toNat ≤ a.toNat ∧ a.toNat < (stg g).toNat + c) →
      d'.dmem.get? a = d.dmem.get? a) : CP o M m0 c g' d' := by
  obtain ⟨hm, hc, hle⟩ := h
  have e : stg g' = stg g := by rw [stg, stg, h22]
  refine ⟨esAt_keep hm fun i hi => hk _ (.inl ?_), fun i hi => ?_, hle⟩
  · simp only [List.length_ofFn] at hi
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [e, hk _ (.inr (.inl (by rw [toNat_add_ofNat _ _ (by omega)]; omega))), hc i hi,
      hk _ (.inr (.inr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)))]

omit [Host] in
/-- A change of memory only past the stage keeps it (`MQ`). -/
theorem mq_keep {g g' : Nat → BitVec 64} {d d' : MachineData} (h : MQ values r identity index g d)
    (h22 : g' 22 = g 22) (h33 : g' 33 = g 33) (hns : (stg g).toNat + 3072 < 2 ^ 64)
    (hk : ∀ a, (stg g).toNat ≤ a.toNat → a.toNat < (stg g).toNat + 3072 → d'.dmem.get? a = d.dmem.get? a) :
    MQ values r identity index g' d' := by
  have e : stg g' = stg g := by rw [stg, stg, h22]
  unfold MQ at h ⊢
  rw [e, h33]
  refine stage_keep (W := fun a => ¬((stg g).toNat ≤ a.toNat ∧ a.toNat < (stg g).toNat + 3072))
    (fun a ha => hk a (not_not.mp ha).1 (not_not.mp ha).2) h fun e he i hi hw => hw ?_
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The regions `baseRs 712`: of kinds apart from the task's rows' and from a callee's stack. -/
theorem base_kinds (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {c : Cut2} (hc : c.rs.take 17 = baseRs 712) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S Os m0 g d) (hf : Fixed m0 48 g) {j : Nat} (hj : j < 17) {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[j]? = some (b, n)) :
    ∃ kd : Kd, kd.apart (.out 1) = true ∧ kd.apart (.stk 3840 S) = true ∧ InK S inp Os labRs m0 kd b n :=
  ⟨(ksL 712).getD j .frm, by interval_cases j <;> simp [ksL, Kd.apart],
    by interval_cases j <;> simp [ksL, Kd.apart], (base_inK hpre hS hB hf hc (by omega) j hj b n h).1⟩

/-- A cut with the regions `baseRs 712` only. -/
theorem base_kinds' (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {c : Cut2} (hc : c.rs = baseRs 712) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S Os m0 g d) (hf : Fixed m0 48 g) :
    ∀ (j : Nat) b n, (c.regions g)[j]? = some (b, n) →
      ∃ kd : Kd, kd.apart (.out 1) = true ∧ kd.apart (.stk 3840 S) = true ∧ InK S inp Os labRs m0 kd b n :=
  fun j b n h => base_kinds hpre hS (by rw [hc]; rfl) hB hf (by
    by_contra hj
    rw [Cut.regions_get, hc, List.getElem?_eq_none (by simp [baseRs]; omega)] at h
    cases h) h

/-- `f1243`'s regions: `baseRs 712` and the output's word, read-only. -/
theorem f1243_kinds' (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S Os m0 g d) (hf : Fixed m0 48 g) (h106 : g 106 = objA m0 7) :
    ∀ (j : Nat) b n, (f1243.regions g)[j]? = some (b, n) →
      ∃ kd : Kd, kd.apart (.out 1) = true ∧ kd.apart (.stk 3840 S) = true ∧ InK S inp Os labRs m0 kd b n := by
  intro j b n h
  rcases Nat.lt_or_ge j 17 with hj | hj
  · exact base_kinds hpre hS rfl hB hf hj h
  · obtain ⟨-, rfl, rfl⟩ := one_new (B := f1243) rfl hj h
    exact ⟨.rd, rfl, rfl, by rw [h106]; exact out_inK hpre⟩

/-! ## The final store and the head's `memcpy` -/

omit [Host] in
/-- The values the final store's leaf computes: the rows' address, their bytes, the head. -/
theorem fvals [Kraken.Labels] {env : Env} {a : Nat} (h3 : (env.vars 3).toNat = index)
    (hld : env.load 17 0 8 = dst) (hn32 : a - 32 * index ≤ 32)
    (hn' : (nRows.eval env).toNat = a - 32 * index)
    (hL : Fo.2 = 96 * (a - 32 * index)) (hnw : Fo.1.toNat + Fo.2 ≤ 2 ^ 64) (hal : dst.toNat % 8 = 0) :
    oS.eval env = Fo.1 ∧ (lS.eval env).toNat = Fo.2 ∧ ((FoldWindow.minS lS gS).eval env).toNat = hdB Fo := by
  have eo : oS.eval env = Fo.1 := by
    show BinOp.apply .add .W64 (m3072.eval env) (env.load 17 0 8) = dst + BitVec.ofNat 64 (3072 * index)
    rw [add64, m3072_eval, h3, hld, BitVec.add_comm]
  have el : (lS.eval env).toNat = Fo.2 := by
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (nRows.eval env) 5#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (nRows.eval env) 5#64) 2#64)).toNat = _
    rw [add64, mul2, shl5, BitVec.toNat_add, BitVec.toNat_mul, shl5_toNat _ (by omega), hn', hL]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  refine ⟨eo, el, ?_⟩
  rw [minS_eval, el]
  by_cases h0 : Fo.2 = 0
  · unfold hdB; rw [h0]; simp
  have hx8 : Fo.1.toNat % 8 = 0 := by
    show (dst + BitVec.ofNat 64 (3072 * index)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eg : gS.eval env = BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 Fo.1
      (BitVec.ofNat 64 56)) (BitVec.ofNat 64 18446744073709551552)) Fo.1 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (env.load 17 0 8)
      (BinOp.apply .add .W64 (m3072.eval env) (BitVec.ofNat 64 56))) (BitVec.ofNat 64 18446744073709551552))
      (BinOp.apply .add .W64 (m3072.eval env) (env.load 17 0 8)) = _
    rw [add64, add64, add64, m3072_eval, h3, hld, ← BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (3072 * index)) dst]
    rfl
  rw [eg, gap_toNat hx8 (by omega)]
  rfl

theorem hld (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S Os m0 g d) (h106 : g 106 = objA m0 7) :
    (f1243.envAt k g d).load 17 0 8 = dst := by
  obtain ⟨-, hu, -, hw⟩ := env_out hpre
  rw [load_inp hpre hS hB rfl (a := objA m0 7) (by
    rw [ProverAsm.Bus.X64.Rms.base_of (c := f1243) (r := 17) (j := 106) (n := 8) rfl, h106]; exact BitVec.add_zero _)
    hw hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The final store and the head's `memcpy`**: the rows' length check, then to `c1275`. -/
theorem f1243_step (hp : Placed code k)
    (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA0 : AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243 (QE M m0) g st) :
    Eventually C.tr (fun st' =>
      ∃ g', AtC pairs rows identity values r identityPairs eq dst index S k m0 c1275 (Q75 Fo M m0) g' st') st := by
  obtain ⟨hB, tq, mq, hQF, h106⟩ := hA0.p
  have hf := hA0.fixed
  have hA := atC_of hpre (by omega) hA0 fun j b n h _ =>
    (f1243_kinds' hpre hS hB hf h106 j b n h).imp fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hsz := sizes hpre
  have e3 := g3_index hpre hf
  have h33 := tq.2.1
  simp only [LayerState.pairsPerTask] at h33
  have hal := hpre.2.2.2.2.2.2.1
  have hc' : (BinOp.apply .mul .W64 (nRows.eval (f1243.envAt k g st.data)) (BitVec.ofNat 64 4)).toNat < 129 :=
    nrows_lt (a := (g 33).toNat) rfl e3 (by omega) (first_le hpre tq) (by omega)
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [1344]) (jt := jumpTargets) wFS ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the rows' length check fails: excluded
    have c : (!(CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (nRows.eval (f1243.envAt k g st.data)) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 129))) = true := hc.1
    rw [ult64] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hc' c
  · -- the head's `memcpy`
    let env := f1243.envAt k g st.data
    have hn := nrows_ok (env := env) (a := (g 33).toNat) rfl e3 (by omega) (by omega) hc'
    have hL := fo2 hpre tq
    have hl := hld (k := k) hpre (by omega) (d := st.data) hB h106
    obtain ⟨eo, el, eh⟩ := fvals (env := env) e3 hl hn.2.1 hn.2.2 hL hnO hal
    obtain ⟨hhd, hhd64⟩ := hdB_le Fo
    have b1 : env.regions[1]? = some (reg m0 .rdi, 96) := by
      have h : env.regions[1]? = some (g 5, 96) := region_rs (c := f1243) (rs := f1243.rs) rfl (by decide)
      rwa [show g 5 = reg m0 .rdi from hf.regs .rdi] at h
    have hmsg : MsgAt st1.data.dmem (reg m0 .rdi) M := msgAt_of_store hm b1 hnm storeFS hQF
    obtain ⟨hkF, hcov⟩ := Bool.and_eq_true _ _ |>.mp kF
    obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hkF
    have kv := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
    refine (mcall (Q := fun g d => TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ QE M m0 g d)
      (Q' := fun g d => TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ Q75 Fo M m0 g d)
      hpre hS hcpy hSm hA rfl rfl (fun j b n h => f1243_kinds' hpre hS hB hf h106 j b n h) rfl rfl hm hpc rfl
      cF (by decide) hkeep hcov ?_ (dst' := Fo.1) (src := stg g) (len := hdB Fo) ?_ ?_ ?_
      (.inl ⟨le_rfl, by omega⟩) ⟨by omega, by omega⟩
      (fun d hB' => task_alias rfl hB' (by rw [kv 60 (by decide)]; exact tq.2.2)) fun d2 hcp hso hch => ?_).monoR
      fun st2 h => ⟨_, h⟩
    · -- RSP the return slot
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 7 (-8)) aF.1]
      show env.base 7 + BitVec.ofInt 64 (-8) = g 23
      rw [base_of (c := f1243) (loc := 712) rfl (by decide), hB.g23, BitVec.sub_eq_add_neg]
      rfl
    · rw [show reg st1.data .rdi = _ from hm.regs .rdi oS aF.2.1, eo]
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 7 712) aF.2.2.1]
      show env.base 7 + BitVec.ofInt 64 712 = g 22 + BitVec.ofNat 64 712
      rw [base_of (c := f1243) (loc := 712) rfl (by decide)]
      rfl
    · rw [show reg st1.data .rdx = _ from hm.regs .rdx (FoldWindow.minS lS gS) aF.2.2.2, eh]
    · -- at `c1275`
      have hstg : ∀ i < 3072,
          d2.dmem.get? (stg g + BitVec.ofNat 64 i) = st1.data.dmem.get? (stg g + BitVec.ofNat 64 i) :=
        fun i hi => hso _ (fun h => by
          rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega)
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      have hstg0 : ∀ i < 3072,
          d2.dmem.get? (stg g + BitVec.ofNat 64 i) = st.data.dmem.get? (stg g + BitVec.ofNat 64 i) :=
        fun i hi => hch _ (fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
          rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
          simp only [limWB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hq
          rcases hq with rfl | rfl | rfl
          · have eb : b = g 22 := (base_get (c := f1243) (loc := 712) rfl (j := 7) (by decide) hb).1
            simp only at h1 h2; rw [eb] at h1 h2; omega
          · have eb : b = g 5 := (base_get (c := f1243) (loc := 712) rfl (j := 1) (by decide) hb).1
            simp only at h1 h2
            rw [eb, show g 5 = reg m0 .rdi from hf.regs .rdi] at h1 h2; omega
          · have eb : b = g 23 := (base_get (c := f1243) (loc := 712) rfl (j := 8) (by decide) hb).1
            have := g23_toNat hpre hS hf hB.g22 hB.g23
            simp only at h1 h2; rw [eb] at h1 h2; omega)
          (fun h => by rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega)
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      obtain ⟨v70, v71, v72, v73, v74⟩ := vF
      refine ⟨⟨by rw [kv 32 (by decide)]; exact tq.1, by rw [kv 33 (by decide)]; exact tq.2.1,
        by rw [kv 60 (by decide)]; exact tq.2.2⟩,
        mq_keep mq (kv 22 (by decide)) (kv 33 (by decide)) (by omega) (fun a h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := addr_of_range h1 (show a.toNat < (stg g).toNat + 3072 from h2)
          exact hstg0 i hi), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · refine ⟨esAt_keep hmsg fun i hi => hso _ (fun h => ?_) ?_, fun i hi => ?_, hhd⟩
        · simp only [List.length_ofFn] at hi
          rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
          unfold Apart at hapMO; omega
        · simp only [List.length_ofFn] at hi
          rw [toNat_add_ofNat _ _ (by omega)]; omega
        · rw [show stg (gOf σFS env) = stg g by rw [stg, stg, kv 22 (by decide)]; rfl, hcp i hi, hstg i (by omega)]
      · rw [gOf_lookup v70, eo]
      · rw [gOf_lookup v72, gOf_lookup v71]
        show env.load 17 0 8 + m3072.eval env = _
        rw [hl, m3072_eval]
        show dst + BitVec.ofNat 64 (3072 * (g 3).toNat) = _
        rw [e3]
        rfl
      · rw [gOf_lookup v74, eh]
      · rw [gOf_lookup v73]
        show (BinOp.apply .sub .W64 (lS.eval env) ((FoldWindow.minS lS gS).eval env)).toNat = _
        rw [sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, el, eh]; exact hhd), el, eh]


/-! ## The local area's writes -/

/-- A write of the local area's first 712 bytes is below the stage. -/
theorem limM_range (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S Os m0 g d) (hf : Fixed m0 48 g) {a : BitVec 64} (h : InLim (c.envAt k g d) limM a) :
    (rspOf m0).toNat - 3832 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3120 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limM, List.mem_singleton] at hq
  subst hq
  have eb : b = g 22 := (base_get hc (j := 7) (by decide) hb).1
  have t22 := g22_toNat hpre hS hf hB.g22
  have := (TaskPre.stack hpre.1).1
  simp only at h1 h2
  rw [eb] at h1 h2
  omega

/-- The bytes `CP` and the stage read are past a write of the local area's first 712 bytes. -/
theorem cp_lim (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S Os m0 g d) (hf : Fixed m0 48 g) {a : BitVec 64}
    (ha : ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 96) ∨
      (Fo.1.toNat ≤ a.toNat ∧ a.toNat < Fo.1.toNat + Fo.2) ∨
      ((stg g).toNat ≤ a.toNat ∧ a.toNat < (stg g).toNat + 3072)) :
    ¬InLim (c.envAt k g d) limM a := fun h => by
  have := limM_range hpre hS hc hB hf h
  obtain ⟨-, -, hapMO, hapO, hapM, hSr, -⟩ := copy_facts hpre
  obtain ⟨ts, -⟩ := stg_toNat hpre hS hf hB.g22
  unfold Apart at hapMO
  omega

/-! ## After the head -/

/-- `c1286`'s aliases: the rows' word's, the destination's 64 bytes at the offset from RCX and RSI,
the stage's from RDX. -/
theorem c1286_al {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S Os m0 g d) (h60 : g 60 = objA m0 1)
    (h107 : g 107 = g 77 + g 75) (h79 : g 79 = g 77 + 32#64) (h108 : g 108 + 32#64 = g 78 + g 75) :
    ∀ q ∈ taskAl ++ [(.bin .add .W64 (.var 77) (.var 75), 17, (0 : Int)), (.bin .add .W64 (.var 79) (.var 75), 17, 32),
      (.bin .add .W64 (.var 78) (.var 75), 18, 32)],
      q.1.eval (c1286.envAt k g d) = (c1286.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact task_alias rfl hB h60 q hq
  have b17 : (c1286.envAt k g d).base 17 = g 107 :=
    ProverAsm.Bus.X64.Rms.base_of (c := c1286) (j := 107) (n := 64) rfl g d
  have b18 : (c1286.envAt k g d).base 18 = g 108 :=
    ProverAsm.Bus.X64.Rms.base_of (c := c1286) (j := 108) (n := 64) rfl g d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (g 77) (g 75) = _ + BitVec.ofInt 64 0
    rw [add64, b17, h107, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 79) (g 75) = _ + BitVec.ofInt 64 32
    rw [add64, b17, h107, h79, show BitVec.ofInt 64 32 = 32#64 from rfl]
    abel
  · show BinOp.apply .add .W64 (g 78) (g 75) = _ + BitVec.ofInt 64 32
    rw [add64, b18, show BitVec.ofInt 64 32 = 32#64 from rfl, h108]

/-- `c1286`'s bound: the destination's 64 bytes 32-aligned. -/
theorem c1286_bd {g : Nat → BitVec 64} {d : MachineData} (h : (g 107).toNat % 32 = 0) :
    ∀ q ∈ [alignFact 17 32], (q.1.eval (c1286.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((c1286.envAt k g d).base 17 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [ProverAsm.Bus.X64.Rms.base_of (c := c1286) (j := 107) (n := 64) rfl g d, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, and64', BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Host] in
/-- The rows' address and the head's bytes as `BitVec`s. -/
theorem e74 {g : Nat → BitVec 64} (h74 : (g 74).toNat = hdB Fo) : g 74 = BitVec.ofNat 64 (hdB Fo) :=
  BitVec.eq_of_toNat_eq (by rw [h74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hdB_le Fo; omega)])

/-- **After the head's `memcpy`**: the rest (`c1296`) when no 64 bytes are left after the head, else
the loop (`c1286`). -/
theorem c1275_step (hp : Placed code k)
    (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1275 (Q75 Fo M m0) g st) :
    Eventually C.tr (fun st' => ∃ g',
      AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0) g' st' ∨
      AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g' st') st := by
  obtain ⟨hB, tq, mq, hcp, h70, h7271, h74, h73⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hL := fo2 hpre tq
  have h33 := tq.2.1
  simp only [LayerState.pairsPerTask] at h33
  obtain ⟨hhd, hhd64⟩ := hdB_le Fo
  have hle : Fo.2 ≤ 3072 := by rw [hL]; omega
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [c1286.i, c1296.i]) (jt := jumpTargets) w1275 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no 64 bytes after the head: the rest
    let env := c1275.envAt k g st.data
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 18446744073709551552))
      (BitVec.ofNat 64 0) = true at c1
    rw [eq64, beq_iff_eq] at c1
    have c1' := congrArg BitVec.toNat c1
    rw [m64_toNat, h73, BitVec.toNat_ofNat, Nat.zero_mod] at c1'
    obtain ⟨hk1, hcov⟩ := Bool.and_eq_true _ _ |>.mp k75r
    obtain ⟨hk2, hk5⟩ := Bool.and_eq_true _ _ |>.mp hk1
    obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hk2
    have kv := fun j (hj : j ∈ [70, 73, 74]) => keeps_eval (env := env) hk5 hj
    have kv4 := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
    have hso := hm.sameOutside_within hA.wf (writesWithin_of e75r)
    have e76 : (gOf σ75r env 76).toNat = 0 := by
      rw [gOf_lookup v75r]
      show (BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 18446744073709551552)).toNat = 0
      rw [m64_toNat, h73]; omega
    refine .done _ ⟨_, .inl (fstepF hpre hS hA (fun h => h.1) (A := c1275) (B := c1296) (locA := 712) (locB := 712)
      rfl rfl rfl rfl hm hpc e75r (limB := limM) (limX := []) rfl (fun a ⟨_, hq, _⟩ => by cases hq) hkeep (by decide)
      hcov (fresh2_none (by decide)) (fun hB' => task_alias rfl hB' (by rw [kv4 60 (by decide)]; exact tq.2.2))
      (fun q hq => by cases hq) ?_)⟩
    obtain ⟨tq', mq'⟩ := tqm_keep hpre hS rfl hA.wf hf hB.g22 hm e75r hk4 tq mq
    refine ⟨tq', mq', ?_, by rw [kv 70 (by decide)]; exact h70, by rw [kv 74 (by decide)]; exact h74,
      by rw [kv 73 (by decide)]; exact h73, by rw [e76]; omega⟩
    rw [e76, Nat.add_zero]
    exact CP.keep hcp (kv4 22 (by decide)) hnm hnO (by omega) fun a ha => hso a (cp_lim hpre hS rfl hB hf (by
      rcases ha with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr ⟨h.1, by omega⟩)))
  · -- the loop
    let env := c1275.envAt k g st.data
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 18446744073709551552))
      (BitVec.ofNat 64 0) = false at c1
    rw [eq64, beq_eq_false_iff_ne] at c1
    have c1' : (g 73).toNat - (g 73).toNat % 64 ≠ 0 := fun h => c1 (BitVec.eq_of_toNat_eq (by rw [m64_toNat, h]; rfl))
    rw [h73] at c1'
    obtain ⟨hk1, hcov⟩ := Bool.and_eq_true _ _ |>.mp k75l
    obtain ⟨hk2, hk5⟩ := Bool.and_eq_true _ _ |>.mp hk1
    obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hk2
    have kv := fun j (hj : j ∈ [70, 72, 73, 74]) => keeps_eval (env := env) hk5 hj
    have kv4 := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
    have hso := hm.sameOutside_within hA.wf (writesWithin_of e75l)
    obtain ⟨v75, v76, v77, v78, v79, v71, v107, v108⟩ := v75l
    have b7 : env.base 7 = g 22 := base_of (c := c1275) (loc := 712) rfl (by decide)
    have g74e := e74 h74
    have f75 : gOf σ75l env 75 = 0#64 := by rw [gOf_lookup v75]; rfl
    have f76 : (gOf σ75l env 76).toNat = (Fo.2 - hdB Fo) - (Fo.2 - hdB Fo) % 64 := by
      rw [gOf_lookup v76]
      show (BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 18446744073709551552)).toNat = _
      rw [m64_toNat, h73]
    have f77 : gOf σ75l env 77 = Fo.1 + BitVec.ofNat 64 (hdB Fo) := by
      rw [gOf_lookup v77]
      show BinOp.apply .add .W64 (g 70) (g 74) = _
      rw [add64, h70, g74e]
    have f107 : gOf σ75l env 107 = Fo.1 + BitVec.ofNat 64 (hdB Fo) := by
      rw [gOf_lookup v107]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 70) (g 74)) (BitVec.ofNat 64 0) = _
      rw [add64, add64, h70, g74e, BitVec.add_zero]
    have f78 : gOf σ75l env 78 = stg g + BitVec.ofNat 64 (hdB Fo) + 32#64 := by
      rw [gOf_lookup v78]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (g 74) (env.base 7 + BitVec.ofInt 64 712)) = _
      rw [add64, add64, b7, g74e, stg, show BitVec.ofInt 64 712 = BitVec.ofNat 64 712 from rfl]
      abel
    have f108 : gOf σ75l env 108 = stg g + BitVec.ofNat 64 (hdB Fo) := by
      rw [gOf_lookup v108]
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (g 74) (env.base 7 + BitVec.ofInt 64 712))) (BitVec.ofNat 64 0)) (BitVec.ofNat 64 32) = _
      rw [sub64, add64, add64, add64, b7, g74e, stg, show BitVec.ofInt 64 712 = BitVec.ofNat 64 712 from rfl]
      abel
    have f79 : gOf σ75l env 79 = gOf σ75l env 77 + 32#64 := by
      rw [gOf_lookup v79, f77, ← h7271]
      show BinOp.apply .add .W64 (g 72) (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 74) (g 71))
        (BitVec.ofNat 64 32)) = _
      rw [add64, add64, add64, g74e]
      abel
    have hfL : hdB Fo + 64 ≤ Fo.2 := by omega
    have hal64 := hdB_al hfL
    have t107 : (Fo.1 + BitVec.ofNat 64 (hdB Fo)).toNat = Fo.1.toNat + hdB Fo := toNat_add_ofNat _ _ (by omega)
    have t108 : (stg g + BitVec.ofNat 64 (hdB Fo)).toNat = (stg g).toNat + hdB Fo := toNat_add_ofNat _ _ (by omega)
    obtain ⟨hB', hf'⟩ := bs_next hpre hS hA (fun h => h.1) (B := c1286) rfl hm e75l (limB := limM) (limX := []) rfl
      (fun a ⟨_, hq, _⟩ => by cases hq) hkeep (by decide)
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have i17 : InK S inp Os labRs m0 (.out 1) (gOf σ75l env 107) 64 := by
      rw [f107]
      exact inK_out hpre.1 (j := 1) (q := Fo) rfl (by rw [t107]; omega) (by rw [t107]; omega)
    have i18 : InK S inp Os labRs m0 (.stk 48 3120) (gOf σ75l env 108) 64 := by
      rw [f108]
      exact inK_stk hpre.1 (by omega) le_rfl (by rw [t108]; omega) (by rw [t108]; omega) (by rw [t108]; omega)
    refine .done _ ⟨_, .inr (fstepF hpre hS hA (fun h => h.1) (A := c1275) (B := c1286) (locA := 712) (locB := 712)
      rfl rfl rfl rfl hm hpc e75l (limB := limM) (limX := []) rfl (fun a ⟨_, hq, _⟩ => by cases hq) hkeep (by decide)
      hcov (fresh_copy hpre hS rfl (by decide) hk0 hB' hf' i17 i18)
      (fun hB'' => c1286_al hB'' (by rw [kv4 60 (by decide)]; exact tq.2.2) (by rw [f107, f77, f75, BitVec.add_zero])
        f79 (by rw [f108, f78, f75, BitVec.add_zero]))
      (c1286_bd (by rw [f107, t107]; omega)) ?_)⟩
    obtain ⟨tq', mq'⟩ := tqm_keep hpre hS rfl hA.wf hf hB.g22 hm e75l hk4 tq mq
    have e22 : stg (gOf σ75l env) = stg g := by rw [stg, stg, kv4 22 (by decide)]; rfl
    refine ⟨tq', mq', ?_, by rw [kv 70 (by decide)]; exact h70, by rw [kv 74 (by decide)]; exact h74,
      by rw [kv 73 (by decide)]; exact h73, f76, by rw [f75]; rfl,
      by rw [f75, f76, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega, f77, f79, by rw [f78, e22],
      by rw [f107, f77, f75, BitVec.add_zero], by rw [f108, f78, f75, BitVec.add_zero]⟩
    rw [f75, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    exact CP.keep hcp (kv4 22 (by decide)) hnm hnO (by omega) fun a ha => hso a (cp_lim hpre hS rfl hB hf (by
      rcases ha with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr ⟨h.1, by omega⟩)))

/-! ## The loop -/

/-- **The loop's walk** writes only the destination's 64 bytes (region 17): the stage's (region 18). -/
theorem c1286_mem {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 O H c1286 P g st) (hm : Match (c1286.envAt k g st.data) w1286.S0 st'.data) :
    (∀ a, ¬((g 107).toNat ≤ a.toNat ∧ a.toNat < (g 107).toNat + 64) → st'.data.dmem.get? a = st.data.dmem.get? a) ∧
    ∀ q < 64, st'.data.dmem.get? (g 107 + BitVec.ofNat 64 q) = st.data.dmem.get? (g 108 + BitVec.ofNat 64 q) := by
  have h17 : (c1286.envAt k g st.data).regions[17]? = some (g 107, 64) :=
    region_rs (c := c1286) (rs := c1286.rs) rfl (by decide)
  have h18 : (c1286.envAt k g st.data).regions[18]? = some (g 108, 64) :=
    region_rs (c := c1286) (rs := c1286.rs) rfl (by decide)
  refine ⟨fun a ha => hm.get?_mem0_ro hA.wf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => ha ?_, fun q hq => ?_⟩
  · have hw' := List.all_eq_true.mp w86_r17 w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    rw [hw'.1, h17, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    omega
  · rw [hm.mem 17 (g 107) 64 h17 q hq]
    have hw := List.all_eq_true.mp w86_cp q (List.mem_range.mpr hq)
    rw [beq_iff_eq] at hw
    unfold memByte
    rw [hw]
    show some (Sym.byteOf ((c1286.envAt k g st.data).load 18 (8 * (q / 8)) 8) (q % 8)) = _
    rw [byteOf_load (by omega) le_rfl, Env.base_eq h18, show 8 * (q / 8) + q % 8 = q by omega]
    have hmp := hA.wf.mapped 18 (g 108) 64 h18 q hq
    revert hmp
    show ((st.data.dmem.get? (g 108 + BitVec.ofNat 64 q)).isSome = true →
      some ((st.data.dmem.get? (g 108 + BitVec.ofNat 64 q)).getD 0) = st.data.dmem.get? (g 108 + BitVec.ofNat 64 q))
    cases st.data.dmem.get? (g 108 + BitVec.ofNat 64 q) <;> simp

omit [Host] in
/-- The loop's 64 bytes: the output's 64 bytes at `a`, past the first `c`, are the stage's at `b`. -/
theorem cp64 {o : BitVec 64 × Nat} {M : Msg} {c : Nat} {g : Nat → BitVec 64} {d d' : MachineData} {a b : BitVec 64}
    (h : CP o M m0 c g d) (hc : c + 64 ≤ o.2) (hnm : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64)
    (hno : o.1.toNat + o.2 ≤ 2 ^ 64) (hns : (stg g).toNat + o.2 < 2 ^ 64) (hap : Apart (reg m0 .rdi) 96 o.1 o.2)
    (hsep : o.1.toNat + o.2 ≤ (stg g).toNat ∨ (stg g).toNat + o.2 ≤ o.1.toNat)
    (ha : a.toNat = o.1.toNat + c) (hb : b.toNat = (stg g).toNat + c)
    (m1 : ∀ x : BitVec 64, ¬(a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 64) → d'.dmem.get? x = d.dmem.get? x)
    (m2 : ∀ q < 64, d'.dmem.get? (a + BitVec.ofNat 64 q) = d.dmem.get? (b + BitVec.ofNat 64 q)) :
    CP o M m0 (c + 64) g d' := by
  obtain ⟨hm, hcp, -⟩ := h
  unfold Apart at hap
  refine ⟨esAt_keep hm fun i hi => m1 _ ?_, fun i hi => ?_, hc⟩
  · simp only [List.length_ofFn] at hi
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have hst : d'.dmem.get? (stg g + BitVec.ofNat 64 i) = d.dmem.get? (stg g + BitVec.ofNat 64 i) :=
      m1 _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    by_cases hic : i < c
    · rw [m1 _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), hcp i hic, hst]
    · have ea : o.1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i - c) :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
      have eb : b + BitVec.ofNat 64 (i - c) = stg g + BitVec.ofNat 64 i :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
      rw [ea, m2 _ (by omega), eb, hst]

/-- `c1286`'s addresses: the destination's and the stage's 64 bytes at the offset, inside the rows. -/
theorem c1286_addr (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g st) :
    Fo.2 ≤ 3072 ∧ hdB Fo + (g 75).toNat + 64 ≤ Fo.2 ∧ (g 77).toNat = Fo.1.toNat + hdB Fo ∧
      (g 107).toNat = Fo.1.toNat + hdB Fo + (g 75).toNat ∧
      (stg g + BitVec.ofNat 64 (hdB Fo)).toNat = (stg g).toNat + hdB Fo ∧
      (g 108).toNat = (stg g).toNat + hdB Fo + (g 75).toNat := by
  obtain ⟨hB, tq, mq, hcp, h70, h74, h73, h76, h75m, h75, h77, h79, h78, h107, h108⟩ := hA.p
  obtain ⟨-, hnO, -, hapO, -, hSr, -⟩ := copy_facts hpre
  obtain ⟨ts, -⟩ := stg_toNat hpre hS hA.fixed hB.g22
  have hL := fo2 hpre tq
  obtain ⟨hhd, -⟩ := hdB_le Fo
  have hle : Fo.2 ≤ 3072 := by rw [hL]; have := tq.2.1; simp only [LayerState.pairsPerTask] at this; omega
  have t77 : (g 77).toNat = Fo.1.toNat + hdB Fo := by rw [h77]; exact toNat_add_ofNat _ _ (by omega)
  have t108a : (stg g + BitVec.ofNat 64 (hdB Fo)).toNat = (stg g).toNat + hdB Fo := toNat_add_ofNat _ _ (by omega)
  have e108 : g 108 = stg g + BitVec.ofNat 64 (hdB Fo) + g 75 := by
    rw [← BitVec.add_sub_cancel (g 108) 32#64, h108, h78]; abel
  refine ⟨hle, by omega, t77, by rw [h107, add_toNat (by omega), t77], t108a, ?_⟩
  rw [e108, add_toNat (by rw [t108a]; omega), t108a]

/-- `c1286`'s writes: the destination's 64 bytes, in the task's rows. -/
theorem c1286_lim (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g st) {a : BitVec 64}
    (h : InLim (c1286.envAt k g st.data) limL a) :
    (g 107).toNat ≤ a.toNat ∧ a.toNat < (g 107).toNat + 64 ∧ InRegions Os a := by
  obtain ⟨-, hnO, -⟩ := copy_facts hpre
  obtain ⟨-, hc, -, ht, -⟩ := c1286_addr hpre hS hA
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limL, List.mem_singleton] at hq
  subst hq
  have h17 : (c1286.envAt k g st.data).regions[17]? = some (g 107, 64) :=
    region_rs (c := c1286) (rs := c1286.rs) rfl (by decide)
  rw [h17, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  simp only at h1 h2
  exact ⟨by omega, by omega, _, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    (inRange_iff hnO).mpr ⟨by omega, by omega⟩⟩

/-- The loop with 64 more bytes to copy: the loop again, at the offset 64 on. -/
theorem c1286_more (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g st)
    (hm : Match (c1286.envAt k g st.data) w1286.S0 st'.data)
    (hpc : Stop.Ok (c1286.envAt k g st.data) k st' (.at 1286)) (c1 : (g 75).toNat + 64 < (g 76).toNat)
    (hcp' : CP Fo M m0 (hdB Fo + (g 75).toNat + 64) g st'.data) (hmq : MQ values r identity index g st'.data) :
    ∃ g', AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g' st' ∧
      g' 76 = g 76 ∧ (g' 75).toNat = (g 75).toNat + 64 := by
  obtain ⟨hB, tq, mq, hcp, h70, h74, h73, h76, h75m, h75, h77, h79, h78, h107, h108⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  obtain ⟨hhd, hhd64⟩ := hdB_le Fo
  obtain ⟨hle, hcle, t77, t107, t108a, t108⟩ := c1286_addr hpre hS hA
  have hal64 := hdB_al (o := Fo) (by omega)
  let env := c1286.envAt k g st.data
  obtain ⟨hk1, hcov⟩ := Bool.and_eq_true _ _ |>.mp k86l
  obtain ⟨hk2, hk5⟩ := Bool.and_eq_true _ _ |>.mp hk1
  obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hk2
  have kv := fun j (hj : j ∈ [70, 73, 74, 76, 77, 78, 79]) => keeps_eval (env := env) hk5 hj
  have kv4 := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
  obtain ⟨v75, v107, v108⟩ := v86l
  have f75 : gOf σ86l env 75 = g 75 + 64#64 := by
    rw [gOf_lookup v75]; show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 75) = _; rw [add64, BitVec.add_comm]
  have t75 : (gOf σ86l env 75).toNat = (g 75).toNat + 64 := by rw [f75]; exact toNat_add_ofNat _ _ (by omega)
  have f107 : gOf σ86l env 107 = g 77 + gOf σ86l env 75 := by
    rw [gOf_lookup v107, f75]
    show BinOp.apply .add .W64 (g 77) (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 75)) = _
    rw [add64, add64, BitVec.add_comm (BitVec.ofNat 64 64)]
  have f108 : gOf σ86l env 108 + 32#64 = g 78 + gOf σ86l env 75 := by
    rw [gOf_lookup v108, f75]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 78) (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 75)))
      (BitVec.ofNat 64 32) + 32#64 = _
    rw [sub64, add64, add64, BitVec.sub_add_cancel, BitVec.add_comm (BitVec.ofNat 64 64)]
  have t107' : (gOf σ86l env 107).toNat = Fo.1.toNat + hdB Fo + (g 75).toNat + 64 := by
    have h := add_toNat (x := g 77) (y := gOf σ86l env 75) (by rw [t77, t75]; omega)
    rw [f107, h, t77, t75]; omega
  have t108' : (gOf σ86l env 108).toNat = (stg g).toNat + hdB Fo + (g 75).toNat + 64 := by
    have e : gOf σ86l env 108 = stg g + BitVec.ofNat 64 (hdB Fo) + gOf σ86l env 75 := by
      rw [← BitVec.add_sub_cancel (gOf σ86l env 108) 32#64, f108, h78]; abel
    have h := add_toNat (x := stg g + BitVec.ofNat 64 (hdB Fo)) (y := gOf σ86l env 75) (by rw [t108a, t75]; omega)
    rw [e, h, t108a, t75]; omega
  have hok := e86l
  obtain ⟨hB', hf'⟩ := bs_next hpre hS hA (fun h => h.1) rfl hm hok (limB := limM) (limX := limL) rfl
    (fun a h => .inr (c1286_lim hpre hS hA h).2.2) hkeep (by decide)
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h60' : gOf σ86l env 60 = objA m0 1 := by rw [kv4 60 (by decide)]; exact tq.2.2
  have e22 : stg (gOf σ86l env) = stg g := by rw [stg, stg, kv4 22 (by decide)]; rfl
  refine ⟨_, hA.next (B := c1286) hm hpc hok
    (fresh_copy hpre hS rfl (by decide) hk0 hB' hf'
      (inK_out hpre.1 (j := 1) (q := Fo) rfl (by rw [t107']; omega) (by rw [t107']; omega))
      (inK_stk hpre.1 (by omega) le_rfl (by rw [t108']; omega) (by rw [t108']; omega) (by rw [t108']; omega)))
    (base_aliases hpre (by omega) rfl rfl hB' hf' (c1286_al hB' h60' (by rw [kv 77 (by decide)]; exact f107)
      (by rw [kv 79 (by decide), kv 77 (by decide)]; exact h79) (by rw [kv 78 (by decide)]; exact f108)))
    (base_bounds hpre hS rfl rfl hB' hf' (c1286_bd (by rw [t107']; omega)))
    (fun a h => by
      rcases h with h | h
      · rw [← List.append_assoc] at h
        rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)
        · exact .inr (c1286_lim hpre hS hA h).2.2
      · exact .inr h)
    ⟨hB', ⟨by rw [kv4 32 (by decide)]; exact tq.1, by rw [kv4 33 (by decide)]; exact tq.2.1, h60'⟩,
      mq_keep hmq (kv4 22 (by decide)) (kv4 33 (by decide)) (by omega) fun _ _ _ => rfl,
      ?_, by rw [kv 70 (by decide)]; exact h70, by rw [kv 74 (by decide)]; exact h74,
      by rw [kv 73 (by decide)]; exact h73, by rw [kv 76 (by decide)]; exact h76, by rw [t75]; omega,
      by rw [t75, kv 76 (by decide)]; exact (by omega : (g 75).toNat + 64 + 64 ≤ (g 76).toNat),
      by rw [kv 77 (by decide)]; exact h77,
      by rw [kv 79 (by decide), kv 77 (by decide)]; exact h79,
      by rw [kv 78 (by decide), e22]; exact h78, by rw [kv 77 (by decide)]; exact f107,
      by rw [kv 78 (by decide)]; exact f108⟩,
    kv 76 (by decide), t75⟩
  rw [t75, ← Nat.add_assoc]
  exact CP.keep hcp' (kv4 22 (by decide)) hnm hnO (by omega) fun _ _ => rfl

/-- The loop with fewer than 64 bytes left: the rest (`c1296`). -/
theorem c1286_rest (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g st)
    (hm : Match (c1286.envAt k g st.data) w1286.S0 st'.data)
    (hpc : Stop.Ok (c1286.envAt k g st.data) k st' (.at 1296)) (c1 : (g 76).toNat ≤ (g 75).toNat + 64)
    (hcp' : CP Fo M m0 (hdB Fo + (g 75).toNat + 64) g st'.data) (hmq : MQ values r identity index g st'.data) :
    AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0)
      (gOf σ86r (c1286.envAt k g st.data)) st' := by
  obtain ⟨hB, tq, mq, hcp, h70, h74, h73, h76, h75m, h75, h77, h79, h78, h107, h108⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  obtain ⟨hhd, hhd64⟩ := hdB_le Fo
  obtain ⟨hle, hcle, t77, t107, t108a, t108⟩ := c1286_addr hpre hS hA
  let env := c1286.envAt k g st.data
  obtain ⟨hk1, hcov⟩ := Bool.and_eq_true _ _ |>.mp k86r
  obtain ⟨hk2, hk5⟩ := Bool.and_eq_true _ _ |>.mp hk1
  obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hk2
  have kv := fun j (hj : j ∈ [70, 73, 74, 76]) => keeps_eval (env := env) hk5 hj
  have kv4 := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
  have hok := e86r
  obtain ⟨hB', hf'⟩ := bs_next hpre hS hA (fun h => h.1) rfl hm hok (limB := limM) (limX := limL) rfl
    (fun a h => .inr (c1286_lim hpre hS hA h).2.2) hkeep (by decide)
  have h60' : gOf σ86r env 60 = objA m0 1 := by rw [kv4 60 (by decide)]; exact tq.2.2
  refine hA.next (B := c1296) hm hpc hok (fresh2_none (by decide))
    (base_aliases hpre (by omega) rfl rfl hB' hf' (task_alias rfl hB' h60'))
    (base_bounds hpre hS rfl rfl hB' hf' (fun q hq => by cases hq))
    (fun a h => by
      rcases h with h | h
      · rw [← List.append_assoc] at h
        rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)
        · exact .inr (c1286_lim hpre hS hA h).2.2
      · exact .inr h)
    ⟨hB', ⟨by rw [kv4 32 (by decide)]; exact tq.1, by rw [kv4 33 (by decide)]; exact tq.2.1, h60'⟩,
      mq_keep hmq (kv4 22 (by decide)) (kv4 33 (by decide)) (by omega) fun _ _ _ => rfl,
      ?_, by rw [kv 70 (by decide)]; exact h70, by rw [kv 74 (by decide)]; exact h74,
      by rw [kv 73 (by decide)]; exact h73, by rw [kv 76 (by decide)]; exact h76⟩
  rw [kv 76 (by decide)]
  change CP Fo M m0 (hdB Fo + (g 76).toNat) _ _
  rw [show (g 76).toNat = hdB Fo + (g 75).toNat + 64 - hdB Fo by omega,
    show hdB Fo + (hdB Fo + (g 75).toNat + 64 - hdB Fo) = hdB Fo + (g 75).toNat + 64 by omega]
  exact CP.keep hcp' (kv4 22 (by decide)) hnm hnO (by omega) fun _ _ => rfl

/-- **The loop**: its 64 bytes, then the loop again while 64 more fit, else the rest. -/
theorem c1286_step (hp : Placed code k)
    (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g st) :
    Eventually C.tr (fun st' => ∃ g',
      (AtC pairs rows identity values r identityPairs eq dst index S k m0 c1286 (Q86 Fo M m0) g' st' ∧
        g' 76 = g 76 ∧ (g' 75).toNat = (g 75).toNat + 64) ∨
      AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0) g' st') st := by
  obtain ⟨hB, tq, mq, hcp, h70, h74, h73, h76, h75m, h75, h77, h79, h78, h107, h108⟩ := hA.p
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hA.fixed hB.g22
  obtain ⟨hle, hcle, t77, t107, t108a, t108⟩ := c1286_addr hpre hS hA
  refine At2.walkWr hp hA (wr_at hS hA.fixed hB [(107, 64), (108, 64)] (by decide) fun q hq => by
    have hst := TaskPre.stack hpre.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · intro i hi
      simp only at hi
      refine WIn.sub (W := TaskW S Os m0) _ (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (inRange_iff hnO).mpr ?_⟩)
      show _ ≤ (g 107 + _).toNat ∧ _
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show ∀ i < 64, C.Wr (g 108 + BitVec.ofNat 64 i)
      exact wIn_kind (S := S) (labs := labRs) hpre.1 (by omega) (kd := .stk 48 3120) rfl
        (inK_stk hpre.1 (by omega) le_rfl (by omega) (by omega) (by omega))) (cuts := [c1286.i, c1296.i]) (jt := jumpTargets) w1286 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    obtain ⟨m1, m2⟩ := c1286_mem hA hm
    -- the 64 bytes copied
    have hcp' : CP Fo M m0 (hdB Fo + (g 75).toNat + 64) g st'.data :=
      cp64 hcp (by omega) hnm hnO (by omega) hapMO (by omega) (by omega) (by omega) m1 m2
    have hmq : MQ values r identity index g st'.data :=
      mq_keep mq rfl rfl (by omega) fun a h1 h2 => m1 a (by
        have := hapO
        omega)
    have c1 := hc.1
  · change CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 75)) (g 76) = true at c1
    rw [ult64, decide_eq_true_eq, add64, BitVec.add_comm, toNat_add_ofNat _ _ (by omega)] at c1
    obtain ⟨g', h⟩ := c1286_more hpre hS hA hm hpc c1 hcp' hmq
    exact .done _ ⟨g', .inl h⟩
  · change CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 75)) (g 76) = false at c1
    rw [ult64, decide_eq_false_iff_not, Nat.not_lt, add64, BitVec.add_comm, toNat_add_ofNat _ _ (by omega)] at c1
    exact .done _ ⟨_, .inr (c1286_rest hpre hS hA hm hpc c1 hcp' hmq)⟩

/-! ## The rest's `memcpy` and the return -/

/-- `c1306`'s aliases: the rows' word's, the frame's words past the local area. -/
theorem c1306_al {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S Os m0 g d) (h60 : g 60 = objA m0 1) :
    ∀ q ∈ taskAl ++ (List.range 8).map fun (j : Nat) => (Sym.ptr 7 (3784 + 8 * (j : Int)), 0, 8 * (j : Int)),
      q.1.eval (c1306.envAt k g d) = (c1306.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact task_alias rfl hB h60 q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  show (c1306.envAt k g d).base 7 + BitVec.ofInt 64 (3784 + 8 * (j : Int)) =
    (c1306.envAt k g d).base 0 + BitVec.ofInt 64 (8 * (j : Int))
  rw [base_of (c := c1306) (loc := 712) rfl (by decide), base_of (c := c1306) (loc := 712) rfl (by decide)]
  show g 22 + _ = g 17 + _
  rw [hB.g22, show (3784 + 8 * (j : Int)) = ((3784 + 8 * j : Nat) : Int) by push_cast; ring,
    show (8 * (j : Int)) = ((8 * j : Nat) : Int) by push_cast; ring, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofNat_add]
  abel

/-- **The rest's `memcpy`**: the rows' last bytes, to `c1306`, the rows copied whole. -/
theorem c1296_step (hp : Placed code k)
    (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0) g st) :
    Eventually C.tr (fun st' => ∃ g',
      AtC pairs rows identity values r identityPairs eq dst index S k m0 c1306 (fun g d => CP Fo M m0 Fo.2 g d) g' st')
      st := by
  obtain ⟨hB, tq, mq, hcp, h70, h74, h73, h76⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hL := fo2 hpre tq
  obtain ⟨hhd, hhd64⟩ := hdB_le Fo
  have hle : Fo.2 ≤ 3072 := by rw [hL]; have := tq.2.1; simp only [LayerState.pairsPerTask] at this; omega
  have hx8 : Fo.1.toNat % 8 = 0 := by
    show (dst + BitVec.ofNat 64 (3072 * index)).toNat % 8 = 0
    have := hpre.2.2.2.2.2.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hh8 := hdB_8 hx8 (by rw [hL]; omega)
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := []) (jt := jumpTargets) w1296 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := c1296.envAt k g st.data
  obtain ⟨hk1, hcov⟩ := Bool.and_eq_true _ _ |>.mp k96
  obtain ⟨hkeep, hk4⟩ := Bool.and_eq_true _ _ |>.mp hk1
  have kv4 := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk4 hj
  have b7 : env.base 7 = g 22 := base_of (c := c1296) (loc := 712) rfl (by decide)
  have eor : BinOp.apply .or .W64 (g 76) (g 74) = BitVec.ofNat 64 (hdB Fo + (g 76).toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [or_add (by rw [h76]; omega) (by rw [h74]; omega), h74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have h73e : (BinOp.apply .and .W32 (g 73) (BitVec.ofNat 64 56)).toNat = (Fo.2 - hdB Fo) % 64 := by
    rw [and56 (by rw [h73]; omega), h73]
  have hD : hdB Fo + (g 76).toNat + (Fo.2 - hdB Fo) % 64 = Fo.2 := by rw [h76]; omega
  refine (mcall (Q := fun g d => TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ Q96 Fo M m0 g d)
    (Q' := fun g d => TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ CP Fo M m0 Fo.2 g d)
    hpre hS hcpy hSm hA rfl rfl (base_kinds' hpre hS rfl hB hf) rfl rfl hm hpc rfl
    c96 rfl hkeep hcov ?_ (dst' := Fo.1 + BitVec.ofNat 64 (hdB Fo + (g 76).toNat))
    (src := stg g + BitVec.ofNat 64 (hdB Fo + (g 76).toNat)) (len := (Fo.2 - hdB Fo) % 64) ?_ ?_ ?_ ?_ ?_
    (fun d hB' => c1306_al hB' (by rw [kv4 60 (by decide)]; exact tq.2.2)) fun d2 hcp2 hso hch => ?_).monoR
    fun st2 h => ⟨_, h⟩
  · rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 7 (-8)) a96.1]
    show env.base 7 + BitVec.ofInt 64 (-8) = g 23
    rw [b7, hB.g23, BitVec.sub_eq_add_neg]
    rfl
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ a96.2.1]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 76) (g 74)) (g 70) = _
    rw [add64, eor, h70, BitVec.add_comm]
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ a96.2.2.1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 712) (BinOp.apply .add .W64 (env.base 7 + BitVec.ofInt 64 0)
      (BinOp.apply .or .W64 (g 76) (g 74))) = _
    rw [add64, add64, eor, b7, stg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    abel
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ a96.2.2.2]; exact h73e
  · by_cases hw : Fo.1.toNat + (hdB Fo + (g 76).toNat) < 2 ^ 64
    · exact .inl ⟨by rw [toNat_add_ofNat _ _ hw]; omega, by rw [toNat_add_ofNat _ _ hw]; omega⟩
    · refine .inr ⟨by omega, ?_⟩
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := hdB Fo + (g 76).toNat) (by omega),
        show Fo.1.toNat + (hdB Fo + (g 76).toNat) = 2 ^ 64 by omega]
      rfl
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · -- at `c1306`
    have keepA : ∀ a : BitVec 64, ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 96) ∨
        (Fo.1.toNat ≤ a.toNat ∧ a.toNat < Fo.1.toNat + (hdB Fo + (g 76).toNat)) ∨
        ((stg g).toNat ≤ a.toNat ∧ a.toNat < (stg g).toNat + 3072) → d2.dmem.get? a = st.data.dmem.get? a := by
      intro a ha
      have hns : ¬((rspOf m0).toNat - 3840 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3840) := by
        unfold Apart at hapMO; omega
      refine hch a (fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_) (fun h => ?_) hns
      · simp only [List.nil_append, List.mem_singleton] at hq
        subst hq
        have eb : b = g 23 := (base_get (c := c1296) (loc := 712) rfl (j := 8) (by decide) hb).1
        have := g23_toNat hpre hS hf hB.g22 hB.g23
        simp only at h1 h2
        rw [eb] at h1 h2
        unfold Apart at hapMO
        omega
      by_cases hw : Fo.1.toNat + (hdB Fo + (g 76).toNat) < 2 ^ 64
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ hw]; omega), toNat_add_ofNat _ _ hw] at h
        unfold Apart at hapMO; omega
      · unfold InRange at h; omega
    refine ⟨⟨by rw [kv4 32 (by decide)]; exact tq.1, by rw [kv4 33 (by decide)]; exact tq.2.1,
      by rw [kv4 60 (by decide)]; exact tq.2.2⟩,
      mq_keep mq (kv4 22 (by decide)) (kv4 33 (by decide)) (by omega) fun a h1 h2 => keepA a (.inr (.inr ⟨h1, h2⟩)),
      esAt_keep hcp.1 fun i hi => keepA _ (.inl (by
        simp only [List.length_ofFn] at hi; rw [toNat_add_ofNat _ _ (by omega)]; omega)),
      fun i hi => ?_, le_rfl⟩
    have e22 : stg (gOf σ96 env) = stg g := by rw [stg, stg, kv4 22 (by decide)]; rfl
    rw [e22]
    have hst1 : d2.dmem.get? (stg g + BitVec.ofNat 64 i) = st.data.dmem.get? (stg g + BitVec.ofNat 64 i) :=
      keepA _ (.inr (.inr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)))
    by_cases hic : i < hdB Fo + (g 76).toNat
    · rw [keepA _ (.inr (.inl (by rw [toNat_add_ofNat _ _ (by omega)]; omega))), hcp.2.1 i hic, hst1]
    · have ea : Fo.1 + BitVec.ofNat 64 i = Fo.1 + BitVec.ofNat 64 (hdB Fo + (g 76).toNat) +
          BitVec.ofNat 64 (i - (hdB Fo + (g 76).toNat)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show hdB Fo + (g 76).toNat + (i - (hdB Fo + (g 76).toNat)) = i by omega]
      have eb : stg g + BitVec.ofNat 64 (hdB Fo + (g 76).toNat) + BitVec.ofNat 64 (i - (hdB Fo + (g 76).toNat)) =
          stg g + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show hdB Fo + (g 76).toNat + (i - (hdB Fo + (g 76).toNat)) = i by omega]
      have hs1 : st1.data.dmem.get? (stg g + BitVec.ofNat 64 i) = d2.dmem.get? (stg g + BitVec.ofNat 64 i) := by
        have ti : (stg g + BitVec.ofNat 64 i).toNat = (stg g).toNat + i := toNat_add_ofNat _ _ (by omega)
        refine (hso _ (fun h => ?_) (by rw [ti]; omega)).symm
        by_cases hw : Fo.1.toNat + (hdB Fo + (g 76).toNat) < 2 ^ 64
        · rw [inRange_iff (by rw [toNat_add_ofNat _ _ hw]; omega), toNat_add_ofNat _ _ hw, ti] at h
          omega
        · unfold InRange at h; omega
      rw [ea, hcp2 _ (by omega), eb, hs1]

/-- **The return**: the contract's return with the message at RDI and the task's rows at the output. -/
theorem c1306_ret (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC pairs rows identity values r identityPairs eq dst index S k m0 c1306 (fun g d => CP Fo M m0 Fo.2 g d) g
      st) :
    Eventually C.tr (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TaskPost S Os (fun d ↦ MsgAt d (reg m0 .rdi) M ∧
        EsAt d (off dst (3072 * index)) (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
          index).1.toList) m0 st'.data) st := by
  obtain ⟨hB, tq, mq, hmsg, hcp, -⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨hnm, hnO, hapMO, hapO, hapM, hSr, hr8⟩ := copy_facts hpre
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hL := fo2 hpre tq
  have h33 := tq.2.1
  simp only [LayerState.pairsPerTask] at h33
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := []) (jt := jumpTargets) w1306 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exitAl hm hpc exit1306
  have hww : writesWithin w1306.S0 [] = true := by
    have := exit1306
    simp only [exitAlOk, Bool.and_eq_true] at this
    exact this.2
  have hso := hm.sameOutside_within hA.wf hww
  have hk : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a => hso a fun ⟨_, hq, _⟩ => by cases hq
  refine .done _ ⟨h1, h2, hm.df.trans hB.df, h3, fun a ha => ?_, ?_, ?_⟩
  · rw [hk a]; exact hB.mem a fun h => ha (h.elim .inr .inl)
  · exact esAt_keep hmsg fun i _ => hk _
  · -- the rows: the stage's, copied
    have hrows :=
      famsRows (values := values) (r := r) (identityPairs := identityPairs) hpre.2.2.2.2.1 eq pairs rows index
    rw [hrows]
    have hlen : 24 * ((List.range (4 * (min (2 * min (index * 16 + 16) pairs) rows - 32 * index))).map
        (stageVal values r identity index)).length = Fo.2 := by
      rw [List.length_map, List.length_range, hL, h33]; omega
    have hes := stage_es mq (by rw [h33]; omega) (by unfold NoWrap; rw [h33]; omega)
    rw [h33] at hes
    refine esAt_keep (esAt_copied hes (by rw [hlen]; exact hcp) (by rw [hlen]; exact hnO)) fun i _ => hk _

/-! ## From the final store to the return -/

/-- **From the final store** (the totals the message `M`): the contract's return with the message at
RDI and the task's rows at the output. -/
theorem f1243_ret (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (hcpy : MemcpyW C rt Sm) (hSm : Sm + 3840 ≤ S) {M : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243 (QE M m0) g st) :
    Eventually C.tr (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TaskPost S Os (fun d ↦ MsgAt d (reg m0 .rdi) M ∧
        EsAt d (off dst (3072 * index)) (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
          index).1.toList) m0 st'.data) st := by
  have fin : ∀ st g, AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0) g st →
      Eventually C.tr (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        TaskPost S Os (fun d ↦ MsgAt d (reg m0 .rdi) M ∧
          EsAt d (off dst (3072 * index)) (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
            index).1.toList) m0 st'.data) st := fun st g hA =>
    (c1296_step hp hpre hS hcpy hSm hA).bindR fun _ ⟨_, hA'⟩ => c1306_ret hp hpre hS hA'
  have lp : ∀ {n : Nat} {st : MachineState}, (∃ g, AtC pairs rows identity values r identityPairs eq dst index S k m0
      c1286 (Q86 Fo M m0) g st ∧ n = (g 76).toNat - (g 75).toNat) →
      Eventually C.tr (fun st => ∃ g,
        AtC pairs rows identity values r identityPairs eq dst index S k m0 c1296 (Q96 Fo M m0) g st) st := by
    refine loop (fun n st => ∃ g, AtC pairs rows identity values r identityPairs eq dst index S k m0
      c1286 (Q86 Fo M m0) g st ∧ n = (g 76).toNat - (g 75).toNat) ?_
    rintro n st ⟨g, hA, hn⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, hle, -⟩ := hA.p
    refine (c1286_step hp hpre hS hA).monoR fun st' ⟨g', h⟩ => ?_
    rcases h with ⟨hA', e76, e75⟩ | hA'
    · exact .inr ⟨_, by rw [e76, e75]; omega, g', hA', rfl⟩
    · exact .inl ⟨g', hA'⟩
  refine (f1243_step hp hpre hS hcpy hSm hA).bindR fun st1 ⟨g1, hA1⟩ => ?_
  refine (c1275_step hp hpre hS hA1).bindR fun st2 ⟨g2, h2⟩ => ?_
  rcases h2 with hA2 | hA2
  · exact fin st2 g2 hA2
  · exact (lp ⟨g2, hA2, rfl⟩).bindR fun st3 ⟨g3, hA3⟩ => fin st3 g3 hA3

end

end ProverAsm.Bus.X64.Fams
