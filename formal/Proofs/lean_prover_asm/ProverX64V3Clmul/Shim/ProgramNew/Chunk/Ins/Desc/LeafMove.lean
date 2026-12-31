module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.LWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Entry
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Memmove

/-!
# A non-full leaf's insert at `i < L` (`LeafMove`)

From `LM1 i` (the keys from `i` on moved one slot up), the values' `memmove` (`memmove_call`) to
`LM2 i`, the values moved too (`atIns_vals`); from `LM2 i` the new entry written at `i`, the length
one more, to the key's entry `PG` (`entry_step`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The cuts and the leaves -/

theorem rs_LM1 (i : Nat) : (LM1 i).rs.take 11 = baseRs := by
  have : (LM1 i).rs = (LM1 0).rs := rfl
  rw [this]; decide +kernel

theorem rs_LM2 (i : Nat) : (LM2 i).rs.take 11 = baseRs := by
  have : (LM2 i).rs = (LM2 0).rs := rfl
  rw [this]; decide +kernel

theorem baseOk_LM2 (i : Nat) : Coll.BaseOk (LM2 i) = true := by
  have : Coll.BaseOk (LM2 i) = Coll.BaseOk (LM2 0) := rfl
  rw [this]; decide +kernel

theorem okL1_spec {i : Nat} {lf : Leaf} (h : okL1 i lf = true) :
    lf.stop = .call "memmove" (LM2 i).i ∧
      callOk2 [] [] [] (LM1 i) (LM2 i) 12 lf.S [(0, 0, fsz)] (climV i) [] = true ∧
      lf.S.reg .rdi = some (.ptr 11 ((120 + 24 * i : Nat) : Int)) ∧
      lf.S.reg .rsi = some (.ptr 11 ((96 + 24 * i : Nat) : Int)) ∧
      writesWithin lf.S [(0, 0, fsz)] = true ∧ lf.S.reg .rdx = some mvS ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧
      ((LM1 i).dirty ++ [(0, 0, fsz)]).all (covered [] [] (LM1 i) (LM2 i)) = true := by
  simp only [okL1, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h

theorem okL2_spec {i : Nat} {lf : Leaf} (h : okL2 i lf = true) :
    lf.stop = .at PG.i ∧ edgeOk2 (σI i) (LM2 i) PG 11 lf.S (limI i) = true ∧
      writesWithin lf.S (limI i) = true ∧ insWritesS lenS i lf.S = true ∧
      ((LM2 i).dirty ++ [(0, 0, fsz)]).all (covered (σI i) [] (LM2 i) PG) = true := by
  simp only [okL2, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h

theorem trunc16 (x : BitVec 64) (h : x.toNat < 2 ^ 16) : UnOp.apply .trunc .W16 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt x.isLt

/-- The new length as the code computes it: `g 85 + 1`, its low 16 bits. -/
theorem lenS_eval [Kraken.Labels] {env : Env} {len : Nat} (h : (env.vars 85).toNat = len)
    (hlen : len ≤ 10) : lenS.eval env = BitVec.ofNat 64 (len + 1) := by
  have hx : (env.vars 85 + BitVec.ofNat 64 1).toNat = len + 1 := by
    rw [toNat_add_ofNat (env.vars 85) 1 (by omega), h]
  show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (env.vars 85) (BitVec.ofNat 64 1))) = _
  rw [Chunk.add64, Chunk.trunc32 (env.vars 85 + BitVec.ofNat 64 1) (by rw [hx]; omega),
    trunc16 (env.vars 85 + BitVec.ofNat 64 1) (by rw [hx]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [hx, toNat_small (i := len + 1) (by omega)]

/-! ## The insert -/

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A leaf's insert at `i` after its keys' `memmove`**: the values' `memmove`, then the entry. -/
theorem leafMove (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) (hmm : MemmoveSpec rt Sc) :
    LeafMove rt S := by
  intro r hr cj w i g st hA
  obtain ⟨ns, n, hB, hl, he, hat, hn, hna, hiL, hins, h85, h84⟩ := hA.p
  have hL : n.vals.length < 11 := hins.1
  have hh0 : n.h = 0 := hins.2.2.2.2.2.1
  have hsz : n.size = 368 := by unfold FNode.size; simp [hh0]
  have hi10 : i < 10 := by omega
  have hrt := hB.1.2.2.2.2.2.2.2.2.2.2.2
  have hxN := node_nb (r := r) (cj := cj) (ex := []) (g := g) (d := st.data) hn
  obtain ⟨-, -, -, -, hlt, -, -⟩ := nb_block hrt hxN
  have hlt' : (g 80).toNat + 368 < 2 ^ 64 := by rw [← hna, ← hsz]; exact hlt
  have hx : ((n.a, n.size) : HeapBlock) ∈ flatBlocks ns ++ [] :=
    List.mem_append_left _ (node_mem_flat hn)
  let env := (LM1 i).envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 80, 368) := rfl
  have hext : ∀ q b m, 11 ≤ q → ((LM1 i).regions g)[q]? = some (b, m) → ∀ t < m,
      InRegions (flatBlocks ns ++ []) (b + BitVec.ofNat 64 t) := by
    intro q b m hq hb t ht
    have hq12 : q < 12 := regions_lt (B := (LM1 i).toCut) hb
    obtain rfl : q = 11 := by omega
    have hb' : some (g 80, 368) = some (b, m) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨(n.a, n.size), hx, by
      rw [← hna]; exact ProverAsm.Bus.X64.BTree.inRange_off (by show t < n.size; omega)
        (by show n.size < 2 ^ 64; omega)⟩
  have e84 : g 84 = BitVec.ofNat 64 (8 * (n.vals.length - i)) := by
    apply BitVec.eq_of_toNat_eq
    rw [h84, toNat_small (i := 8 * (n.vals.length - i)) (by omega)]
  -- the values' `memmove`
  obtain ⟨lv, hw⟩ := walkLM1_some i hi10
  have hok := walkLM1_ok i hi10 lv hw
  refine walk_cases hr.1 hw hA.wf (fun lf hlf => ?_) hA.pc hA.m
    fun lf hlf st1 ⟨hm, _, hpc⟩ => ?_
  · rw [(okL1_spec (List.all_eq_true.mp hok lf hlf)).1]
    rfl
  obtain ⟨hstop, hokc, hrdi, hrsi, hww, hrdx, hrsp, hcov⟩ :=
    okL1_spec (List.all_eq_true.mp hok lf hlf)
  rw [hstop] at hpc
  refine Eventually.bind (memmove_call (A := LM1 i) (B := LM2 i) (σc := []) (p := 12)
    (P' := PLM2 rt r cj w i) hr hS hSc hmm hA (ex := flatBlocks ns ++ []) hB.1 (rs_LM1 i) rfl
    hext hm hpc hx (o1 := 120 + 24 * i) (o2 := 96 + 24 * i) (n := 24 * (n.vals.length - i))
    (by omega) (by show _ ≤ n.size; omega) (by show _ ≤ n.size; omega)
    ((hm.regs .rdi _ hrdi).trans (by rw [eval_ptr hb11, hna]))
    ((hm.regs .rsi _ hrsi).trans (by rw [eval_ptr hb11, hna]))
    (by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
      show (BinOp.apply .add .W64 (g 84) (BinOp.apply .mul .W64 (g 84) (BitVec.ofNat 64 2))).toNat = _
      rw [Chunk.add64, Chunk.mul64, e84, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
        toNat_small (i := 8 * (n.vals.length - i) + 8 * (n.vals.length - i) * 2) (by omega)]
      omega)
    hrsp hww hokc
    (fun t ht => by
      show InLim env [(11, 120 + 24 * i, 360)] (n.a + BitVec.ofNat 64 (120 + 24 * i + t))
      rw [hna]
      exact inLim_one_of hb11 hlt' (by omega) (by omega) (by omega))
    (fun a ha => by
      obtain ⟨t, -, ht, rfl⟩ := inLim_one (lo := 120 + 24 * i) (hi := 360) hb11 hlt' (by omega) ha
      exact ⟨(n.a, n.size), hx, by
        rw [← hna]; exact ProverAsm.Bus.X64.BTree.inRange_off (by show t < n.size; omega)
          (by show n.size < 2 ^ 64; omega)⟩)
    hcov (Nat.le_of_eq rfl) rfl rfl fun d2 hb2 hdst hoth hxk => ?_) fun st2 hA2 => ?_
  · -- after it: the keys and the values moved
    have hgC : gC [] [] [] env d2 = g := funext fun _ => rfl
    rw [hgC]
    have hins2 : n.AtIns d2.dmem i true true :=
      atIns_vals hins (by omega) (fun t ht => hdst t ht)
        fun t ht hno => hxk t (by show t < n.size; omega) (by omega)
    refine ⟨ns, n, ⟨hb2, hB.2⟩, hl, he, fun m hmn hma => (hat m hmn hma).congr fun b hb => ?_, hn,
      hna, hiL, hins2, h85, h84⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hoth _ (List.mem_append_left _ (node_mem_flat hmn)) fun he' => hma (congrArg Prod.fst he')
  -- the new entry
  generalize gC [] [] [] env st2.data = g2 at hA2
  obtain ⟨ns2, n2, hB2, hl2, he2, hat2, hn2, hna2, hiL2, hins2, h852, -⟩ := hA2.p
  have hL2 : n2.vals.length < 11 := hins2.1
  obtain ⟨lv2, hw2⟩ := walkLM2_some i hi10
  have hok2 := walkLM2_ok i hi10 lv2 hw2
  refine walk_cases hr.1 hw2 hA2.wf (fun lf hlf => ?_) hA2.pc hA2.m
    fun lf hlf st3 ⟨hm3, _, hpc3⟩ => ?_
  · rw [(okL2_spec (List.all_eq_true.mp hok2 lf hlf)).1]
    trivial
  obtain ⟨hstop2, hedge, hww2, hwr, hcov2⟩ := okL2_spec (List.all_eq_true.mp hok2 lf hlf)
  rw [hstop2] at hpc3
  exact .done _ (.inr (entry_step (A := LM2 i) (i := i) (len := lenS) hr hS hA2 (baseOk_LM2 i)
    (rs_LM2 i) rfl (fun j hj => by interval_cases j <;> rfl) hB2 hl2 he2 hat2 hn2 hna2
    hiL2.le (by omega) hins2 hm3 hpc3 hedge hww2 hwr (lenS_eval h852 (by omega)) hcov2))

end

end

#guard_axioms leafMove

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
