module

public import ProverAsm.Bus.X64.VFold.Out
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.VFold.Add.Run
public import ProverAsm.Bus.X64.VFold.Add.W33

/-!
# `vertical::fold`'s task: the `add_message` block's exit to `ms`

`c32_ms`: the block's last walk, from `c32` to `ms` (directive 2863), its edge and its facts
checked (`Add.W33`): the accumulators increased by the second half's products (`formulaB`); region
15 now the output group the task writes (`dstG`, ghost 50), new and writable (`out_fresh`); the
ghosts below 100 but 50, the message's total and the folded group kept. At `ms` (`Pms`): `Ph`, the
group not covered, ghost 50 its output's address.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith arith_ok formulaB)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- At `ms`: `Ph`, the group not covered by the tree's runs, ghost 50 its output's address. -/
structure Pms [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  ht : (task inputs i).1 < 3
  nc : Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false
  out : g 50 = off (dst ⟨(task inputs i).1, ht⟩) (1536 * (g 31).toNat)

end

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The ghosts `σ33` keeps: the message's total, the folded group. -/
theorem σ33_kept {env : Env} {j : Nat}
    (hj : j ∈ (List.range 12).map (148 + ·) ++ (List.range 192).map (200 + ·)) :
    gOf Add.σ33 env j = env.vars j := by
  have h := List.all_eq_true.mp Add.kept33 j hj
  revert h
  cases e : Add.σ33.lookup j with
  | none => intro _; exact gOf_none e
  | some s =>
    intro h
    rw [gOf_some e]
    cases s with
    | var j' =>
      simp only [beq_iff_eq] at h
      subst h
      rfl
    | _ => simp at h

/-- **The block's exit to `ms`.** `Q` gives `Ph` and the group not covered; `Q'` follows from `Q`
with the ghosts below 100 but 50, the message's total and the folded group kept, memory outside
the dirty ranges kept. -/
theorem c32_ms (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {G : Vertical.Group} {e : Fin 8 → E}
    (hQ : ∀ g d, Q g d → Ph S inputs dst i m0 g d ∧
      Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false)
    (hQ' : ∀ g g' d d', (∀ j < 100, j ≠ 50 → g' j = g j) → (∀ j < 12, g' (148 + j) = g (148 + j)) →
      (∀ j < 192, g' (200 + j) = g (200 + j)) →
      SameOutside d.dmem d'.dmem (InLim (Add.k0.envAt k g d) dirtyB) → d'.df = d.df → Q g d → Q' g' d')
    (hload : LoadsOkG (Add.blkCtx (k := k)) Q (arith 15 G e)) {S0 : Nat → E} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) Add.c32 (PBk Q Add.BlkG (arith 15 G e) Add.F32 S0) g st) :
    Eventually C.tr (fun st' => ∃ g', (∀ j < 100, j ≠ 50 → g' j = g j) ∧
      At2 k m0 48 (Out S m0) (Hv inputs dst i m0) ms (fun g d => Pms S inputs dst i m0 g d ∧ Q' g d ∧
        AccInv Add.accFacts g fun j => S0 j + mulSumVal (arith 15 G e) formulaB j) g' st') st := by
  obtain ⟨hq, hg, hF, hI⟩ := hA.p
  obtain ⟨hPh, hnc⟩ := hQ g st.data hq
  obtain ⟨-, -, h23, h21, h26, h30, -⟩ := hg
  obtain ⟨-, -, -, -, -, -, ht3, -⟩ := task_facts hpre
  have hok := edgeOk2_of_edgeOkF Add.edge33
  have hww : writesWithin Add.w33.S0 dirtyB = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hPh.toBase) (cuts := [ms.i]) (jt := jumpTargets) Add.w33 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := Add.c32.envAt k g st.data
  let G' := gOf Add.σ33 env
  have hlow : ∀ j < 100, j ≠ 50 → G' j = g j := fun j hj hne => gOf_none (Add.σ33_low hj hne)
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hM' : Mem S inputs dst i m0 st'.data := mem_dirty hpre hS (c := Add.c32) rfl hA hPh.toBase hm hww
  have hPh' : Ph S inputs dst i m0 G' st'.data :=
    hPh.keep hM' ((hm.df).trans hPh.df) (fun j hj => hlow j (by omega) (by omega)) (hlow 99 (by omega) (by omega))
  have hj := grp_mem hPh ht3 hnc
  have h30v : ∀ {env' : Env}, env'.vars 30 = g 30 → env'.vars 30 = BitVec.ofNat 64 (task inputs i).1 :=
    fun h => by rw [h, ← hPh.t]; exact ofNat_toNat64 _
  have hdst : dstG.eval env = off (dst ⟨(task inputs i).1, ht3⟩) (1536 * (g 31).toNat) :=
    dstG_eval hpre (by omega) hPh.mem rfl (t := ⟨(task inputs i).1, ht3⟩)
      ((Env.base_eq (show env.regions[12]? = some (g 27, 24) from rfl)).trans hPh.outs) (h30v rfl)
  have G50 : G' 50 = off (dst ⟨(task inputs i).1, ht3⟩) (1536 * (g 31).toNat) :=
    (gOf_some Add.σ33_50).trans hdst
  have h31 : G' 31 = g 31 := hlow 31 (by omega) (by omega)
  have hlt : ∀ l ∈ labs, 15 + l.2 < 23 ∧ 15 + l.2 ≠ 50 := by decide
  have hlab : ∀ l ∈ labs, G' (15 + l.2) = (Kraken.label! l.1).toBitVec := fun l hl => by
    rw [hlow _ (by have := (hlt l hl).1; omega) (hlt l hl).2]
    exact labs_ghosts hA (c := Add.c32) rfl rfl l hl
  have hfx : Fixed m0 48 G' := hA.fixed.of_low fun j hj => hlow j (by omega) (by omega)
  have hfr : Fresh2 m0 st'.data (Out S m0) ms G' 15 :=
    out_fresh hpre hS hj (c := ms) rfl rfl hfx hPh'.toPl hlab G50 hk
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env dirtyB) := hm.sameOutside_within hA.wf hww
  have hl : ∀ r off q, (arith 15 G e).load r off = some q →
      env.load r off 8 = ProverAsm.Bus.X64.ProductsInto.Kernel.lwk q.2.1 ((arith 15 G e).val q.1 q.2.2) :=
    fun r off q h => by rw [(Add.blkCtx (k := k)).load (c := Add.c32) rfl]; exact hload g st.data hq r off q h
  have hbase : ∀ p ∈ baseRs, p.1 < 25 := by decide
  have hreg : ∀ r < 10, (ms.envAt k G' st'.data).regions[r]? = env.regions[r]? := fun r hr => by
    show (ms.regions G')[r]? = (Add.c32.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, ← List.getElem?_take_of_lt hr,
      ← List.getElem?_take_of_lt (l := Add.c32.rs) hr, show ms.rs.take 10 = baseRs from rfl,
      show Add.c32.rs.take 10 = baseRs from rfl]
    cases hb : baseRs[r]? with
    | none => rfl
    | some p =>
      have := hbase p (List.mem_of_getElem? hb)
      simp only [Option.map_some]
      rw [hlow p.1 (by omega) (by omega)]
  have hnc' : Vertical.covered (vRuns inputs (task inputs i).1) (16 * (G' 31).toNat) (16 * (G' 31).toNat + 16) =
      false := by rw [h31]; exact hnc
  have hout' : G' 50 = off (dst ⟨(task inputs i).1, ht3⟩) (1536 * (G' 31).toNat) := by rw [G50, h31]
  refine .done _ ⟨G', hlow, hA.next (B := ms) hm hpc hok hfr ?_ ?_ ?_
    ⟨⟨hPh', ht3, hnc', hout'⟩,
      hQ' g G' st.data st'.data hlow
        (fun j hj => σ33_kept (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
        (fun j hj => σ33_kept (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
        ((Add.blkCtx (k := k)).inLim (c := Add.c32) rfl g st.data ▸ hso) hm.df hq,
      accInv_step (arith_ok 15 G e) (by rw [Add.factsOk_arith, Add.mulSumSpec_arith]; exact Add.facts33)
        hF hl hI (accNew_sound Add.new33) (accHas_sound (by decide : accHas Add.accFacts = true))⟩⟩
  · -- the aliases: the return slot, the output group at `dstG` and `dstG + 32`
    have hd' : dstG.eval (ms.envAt k G' st'.data) = off (dst ⟨(task inputs i).1, ht3⟩) (1536 * (g 31).toNat) := by
      rw [dstG_eval hpre (by omega) hM' rfl (t := ⟨(task inputs i).1, ht3⟩)
        ((Env.base_eq (show (ms.envAt k G' st'.data).regions[12]? = some (G' 27, 24) from rfl)).trans hPh'.outs)
        (h30v (env' := ms.envAt k G' st'.data) (hlow 30 (by omega) (by omega)))]
      show off _ (1536 * (G' 31).toNat) = _
      rw [h31]
    have hb15 : (ms.envAt k G' st'.data).base 15 = G' 50 :=
      Env.base_eq (show (ms.envAt k G' st'.data).regions[15]? = some (G' 50, 1536) from rfl)
    intro q hq
    simp only [ms, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact alias_ret (c := ms) rfl hPh'.ret st'.data
    · show dstG.eval _ = _ + BitVec.ofInt 64 0
      rw [hd', hb15, G50, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (dstG.eval _) = _ + BitVec.ofInt 64 32
      rw [hd', hb15, G50, ProverAsm.Bus.X64.ProductsInto.badd, BitVec.add_comm,
        show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl]
  · -- the bounds: the block's, region 15 the output group, 32-aligned
    have hd32 := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2 ⟨(task inputs i).1, ht3⟩).1
    have h32 : 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide : 5 ≤ 64)
    have h50 : (G' 50).toNat % 32 = 0 := by
      rw [G50, off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ h32, Nat.add_mod, hd32,
        Nat.mod_mod_of_dvd _ h32]
      omega
    refine Add.blk_bounds (c := ms) rfl rfl ?_ ?_ ?_ ?_ h50 st'.data
    · rw [hlow 23 (by omega) (by omega)]; exact h23
    · rw [hlow 21 (by omega) (by omega)]; exact h21
    · rw [hlow 26 (by omega) (by omega)]; exact h26
    · rw [hlow 30 (by omega) (by omega)]; exact h30
  · -- the dirty ranges: the local area and the frame, their regions the same
    have hd : ∀ q ∈ dirtyB, q.1 < 10 := by decide
    intro a h
    rcases h with h | h
    · obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := h
      have hq : q ∈ dirtyB := (List.mem_append.mp hq').elim id id
      exact .inl ⟨q, hq, b, sz, by rw [hreg q.1 (hd q hq)]; exact hb, h1, h2⟩
    · exact .inr h

end

end

end ProverAsm.Bus.X64.VFold
