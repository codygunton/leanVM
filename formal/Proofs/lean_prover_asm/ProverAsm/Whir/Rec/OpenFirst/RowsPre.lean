module

public import ProverAsm.Whir.Rec.OpenFirst.Calls
public import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# What `rows` asks at level 0's call

`rows_pre`: at directive 3292, with the `ProverData` at `1504(%rsp)`, the positions of the opened groups in a held buffer, and the stack (empty unless its codeword keeps nothing), the whole precondition of
`RowsZeroSpec` holds.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Statement.Whir.X64 (recTables calleeTables)
open ProverAsm.Commit.X64.Rows (RowsMore RowsByte)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open Deployment.C4.Target (L0RowsBacking L0RowsMsg l0Positions l0Positions_facts subBlock_small)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The message that the call gives: the stack, where its codeword keeps nothing. -/
def rowsMsg (a : RecArgs) (m0 : MachineData) : List K := if wordOf m0.dmem a.data 8 = 2 then a.stack else []

/-- Its address. -/
def rowsMsgPtr (a : RecArgs) (m0 : MachineData) : BitVec 64 := if wordOf m0.dmem a.data 8 = 2 then a.stackBuf else 8#64

/-- The leaves of the opened groups, ascending. -/
def leaves (a : RecArgs) (qs : List Nat) : List Nat := l0Positions a.μ a.ρ a.stack qs

end

public section

/-- The third of the regions goes after the codeword's buffer. -/
theorem perm_regs {α : Type} (a b c m g e t : α) (l : List α) : ([a, b, c, m] ++ g :: (l ++ [e, t])).Perm ([a, b, m, g] ++ l ++ [c, e, t]) := by
  simp only [List.cons_append, List.nil_append]
  exact .cons _ (.cons _ (List.perm_middle (l₁ := m :: g :: l) (a := c) (l₂ := [e, t])).symm)

theorem runTables_sub {t : Label × List UInt8} (ht : t ∈ runLayersTables) : t ∈ recTables ++ calleeTables :=
  openTables_sub (by unfold ProverX64V3Clmul.Whir.Open.openTables; exact List.mem_append_left _ ht)

theorem runTables_pos : ∀ t ∈ runLayersTables, 0 < t.2.length := fun t ht ↦ openTables_pos t (by unfold ProverX64V3Clmul.Whir.Open.openTables; exact List.mem_append_left _ ht)

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

/-- **The precondition of `rows`.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem rows_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 16) ≤ S)
    (hpk : ProverDataAt m.dmem (fr m0 1504) a.dataBufs a.μ a.ρ a.stack) (hcb : CodewordBuf m.dmem (fr m0 1504) = CodewordBuf m0.dmem a.data) (htag : wordOf m.dmem (fr m0 1504) 8 = wordOf m0.dmem a.data 8)
    (hst : wordOf m0.dmem a.data 8 = 2 → KsAt m.dmem a.stackBuf a.stack) (hback : L0RowsBacking m.dmem (fr m0 1504) T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes)
    (hzb : ∀ r ∈ zeroBufs a m0, BufOk own r) (hzn : ((zeroBufs a m0).map (·.1)).Nodup) {gp : BitVec 64} {qs : List Nat} (hq0 : qs ≠ []) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (hdi : reg m .rdi = fr m0 256) (hsi : reg m .rsi = fr m0 1576) (hdx : reg m .rdx = fr m0 1504) (hcx : reg m .rcx = rowsMsgPtr a m0) (hr8 : (reg m .r8).toNat = (rowsMsg a m0).length)
    (hr9 : reg m .r9 = gp) (harg : WordAt m.dmem (fr m0 0) 8 (leaves a qs).length) (hg : UsizesAt m.dmem gp (leaves a qs)) (hgb : BufOk own (gp, 8 * (leaves a qs).length))
    (hgn : gp ∉ (zeroBufs a m0).map (·.1)) :
    ProverDataAt m.dmem (fr m0 1504) a.dataBufs a.μ a.ρ a.stack ∧ L0RowsBacking m.dmem (fr m0 1504) T (a.μ - 6 + a.ρ) a.ρ (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6))) (a.stack.length / 2 ^ (a.μ - 6)) ∧
      0 < a.stack.length / 2 ^ (a.μ - 6) ∧ a.stack.length / 2 ^ (a.μ - 6) ≤ rowWordsOf (a.stack.length / 2 ^ (a.μ - 6)) ∧ a.stack.length = a.stack.length / 2 ^ (a.μ - 6) * 2 ^ (a.μ - 6) ∧
      L0RowsMsg m.dmem (fr m0 1504) a.stack (rowsMsg a m0) ∧ reg m .rdx = fr m0 1504 ∧ reg m .rsi = off (fr m0 1504) 72 ∧
      RowsPre rt Sr σ' T pool wp cell { sc with lines := lines' } (a.μ - 6 + a.ρ) a.ρ (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6)))
        (laneMsg a.stack (a.stack.length / 2 ^ (a.μ - 6)) (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6))) (2 ^ (a.μ - 6))) (rowsMsg a m0) (leaves a qs) m ∧
      RowsMore Sr σ' T pool wp { sc with lines := lines' } (a.μ - 6 + a.ρ) (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6))) (leaves a qs) m := by
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have R0 := ro_of hE hI
  have hfr0 : recFrame = 7816 := rfl
  have hSf : Sr + (recFrame + 8) ≤ S := by omega
  have hS : 48 ≤ S := by omega
  have h8 : 8 ≤ recFrame + 8 := by omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨w1, w2⟩ := ProverAsm.Model.Merkle.rowWordsOf_bounds (show a.stack.length / 2 ^ (a.μ - 6) ≤ 64 from d5)
  have hdom : a.μ - 6 + a.ρ = dom a := rfl
  have hdv : a.stack.length / 2 ^ (a.μ - 6) = a.nLanes := rfl
  rw [hdom]
  rw [hdv] at w1 w2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ : 0 < (leaves a qs).length ∧ (leaves a qs).Pairwise (· ≤ ·) ∧ (∀ q ∈ leaves a qs, q < 2 ^ dom a) ∧ (leaves a qs).length ≤ 2 ^ dom a := l0Positions_facts a.μ a.ρ a.stack hq0 hqs
  have p5 : 2 ^ dom a ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) d2
  have pk := hpk
  obtain ⟨hcw, hntt, -, -⟩ := hpk
  rw [hdom, hdv] at hcw
  rw [hdom] at hntt
  have tagAt : UsizeAt m.dmem (fr m0 1504) (wordOf m0.dmem a.data 8) := by
    obtain ⟨-, -, -, deep, maxG, -, -, -, -, hx⟩ := hcw
    rw [← htag]
    rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact (usize_word h0).symm ▸ h0
  have hmsg : L0RowsMsg m.dmem (fr m0 1504) a.stack (rowsMsg a m0) := by
    refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
    · have := (usize_word h2).symm.trans htag
      unfold rowsMsg
      rw [ite_eq_left this.symm]
    · unfold rowsMsg
      rw [ite_eq_right fun hx ↦ h2 (by rw [hx] at tagAt; exact tagAt)]
  have hcw' : CodewordAt m.dmem (fr m0 1504) (dom a) a.ρ (rowWordsOf a.nLanes) (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) (rowsMsg a m0) := by
    obtain ⟨u8, u16, u24, deep, maxG, u32, u40, e1, e2, hx⟩ := hcw
    refine ⟨u8, u16, u24, deep, maxG, u32, u40, e1, e2, ?_⟩
    rcases hx with hx | hx | ⟨h0, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · refine .inr (.inr ⟨h0, ?_⟩)
      rw [hmsg.1 h0]
      exact hx
  have e1504 : off (fr m0 1504) 72 = fr m0 1576 := (fr_off 1504 72).symm
  rw [e1504] at hntt ⊢
  -- The regions.
  have hbuf : ∀ {r : BitVec 64 × Nat}, BufOk own r → NoWrap r.1 r.2 ∧ (∀ q, InRange r.1 r.2 q → Mine S a.ps own m0 q ∧ ¬ scratchRet m Sr q) ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ 8 ≤ r.1.toNat :=
    fun hr ↦ buf_lent H h hSf hr
  have hfr : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → NoWrap (fr m0 o) n ∧ Mapped m.dmem (fr m0 o) n ∧ ∀ q, InRange (fr m0 o) n q → Mine S a.ps own m0 q ∧ ¬ scratchRet m Sr q ∧ scratchRet m0 S q := fun ho ↦ fr_lent H hA h hSf ho
  have fb : ∀ {o n : Nat} {r : BitVec 64 × Nat}, o + n ≤ recFrame → o < recFrame → BufOk own r → Apart (fr m0 o) n r.1 r.2 := fun h1 h2 h3 ↦ fr_buf H hA h hSf h1 h2 h3
  have ff : ∀ {o n o' n' : Nat}, o + n ≤ o' → o' < recFrame → Apart (fr m0 o) n (fr m0 o') n' := fun h1 h2 ↦ fr_fr H hA h hSf h1 h2
  have hbase : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
    have hr1 := H.rsp
    have hrm : (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [h.rsp, H.sub (by omega)]
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hrm]
  have hm8 : (8#64 : BitVec 64).toNat = 8 := rfl
  -- The message: a held buffer, or nothing at address 8.
  have hms : (rowsMsgPtr a m0 = a.stackBuf ∧ rowsMsg a m0 = a.stack ∧ (a.stackBuf, 8 * a.stack.length) ∈ zeroBufs a m0) ∨ (rowsMsgPtr a m0 = 8#64 ∧ rowsMsg a m0 = []) := by
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · refine .inl ⟨ite_eq_left h2, ite_eq_left h2, ?_⟩
      unfold zeroBufs
      rw [ite_eq_left h2]
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact .inr ⟨ite_eq_right h2, ite_eq_right h2⟩
  let mg : BitVec 64 × Nat := (rowsMsgPtr a m0, 8 * (rowsMsg a m0).length)
  have hmg : BufOk own mg ∨ mg = (8#64, 0) := hms.imp (fun ⟨e1, e2, e3⟩ ↦ by show BufOk own (rowsMsgPtr a m0, 8 * (rowsMsg a m0).length); rw [e1, e2]; exact hzb _ e3)
    fun ⟨e1, e2⟩ ↦ by show (rowsMsgPtr a m0, 8 * (rowsMsg a m0).length) = _; rw [e1, e2]; rfl
  have hmk : KsAt m.dmem (rowsMsgPtr a m0) (rowsMsg a m0) := by
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · unfold rowsMsgPtr rowsMsg
      rw [ite_eq_left h2, ite_eq_left h2]
      exact hst h2
    · unfold rowsMsgPtr rowsMsg
      rw [ite_eq_right h2, ite_eq_right h2]
      exact ⟨by show 8 + 0 ≤ 2 ^ 64; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  let rest : List (BitVec 64 × Nat) := (CodewordBuf m0.dmem a.data).toList ++ [(a.dataBufs.ev, 8 * (nttEvals (dom a)).length), (a.dataBufs.tb, tableBytes * dom a)]
  have hrest : ∀ r ∈ rest, r ∈ zeroBufs a m0 := fun r hr ↦ by
    unfold zeroBufs
    simp only [rest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with hr | hr | hr
    · exact .inl (.inr hr)
    · exact .inr (.inl hr)
    · exact .inr (.inr (.inl hr))
  let B : List (BitVec 64 × Nat) := (gp, 8 * (leaves a qs).length) :: rest
  have hB : ∀ r ∈ B, BufOk own r := fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hgb) fun hr ↦ hzb r (hrest r hr)
  have hzl : List.Sublist ((if wordOf m0.dmem a.data 8 = 2 then [(a.stackBuf, 8 * a.stack.length)] else []) ++ rest) (zeroBufs a m0) := by
    unfold zeroBufs
    rw [List.append_assoc]
    refine (List.Sublist.refl _).append ((List.Sublist.refl _).append ?_)
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  have hBn : B.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := bufs_apart h.own hB (by
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, List.Nodup.sublist (((List.sublist_append_right _ _).trans hzl).map _) hzn⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hx
    exact hgn (List.mem_map.mpr ⟨r, hrest r hr, he⟩))
  have hmB : ∀ r ∈ B, Apart mg.1 mg.2 r.1 r.2 := fun r hr ↦ by
    rcases hms with ⟨e1, e2, e3⟩ | ⟨e1, e2⟩
    · have hsr : mg = (a.stackBuf, 8 * a.stack.length) := by show (rowsMsgPtr a m0, 8 * (rowsMsg a m0).length) = _; rw [e1, e2]
      have h2 : wordOf m0.dmem a.data 8 = 2 := by
        by_contra h2
        have : rowsMsg a m0 = [] := ite_eq_right h2
        rw [this] at e2
        rw [← e2] at d7
        exact absurd d7 (Nat.lt_irrefl 0)
      have hnd := List.Nodup.sublist (hzl.map _) hzn
      rw [ite_eq_left h2, List.singleton_append, List.map_cons] at hnd
      have hgs : a.stackBuf ≠ gp := fun he ↦ hgn (he ▸ List.mem_map.mpr ⟨_, e3, rfl⟩)
      have hpw := bufs_apart h.own (rs := (a.stackBuf, 8 * a.stack.length) :: B) (fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hzb _ e3) (hB r)) (by
        rw [List.map_cons, List.map_cons]
        obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hx ↦ (List.mem_cons.mp hx).elim hgs n1, List.nodup_cons.mpr ⟨fun hx ↦ ?_, n2⟩⟩
        obtain ⟨r, hr, he⟩ := List.mem_map.mp hx
        exact hgn (List.mem_map.mpr ⟨r, hrest r hr, he⟩))
      rw [hsr]
      exact (List.pairwise_cons.mp hpw).1 r hr
    · have hsr : mg = (8#64, 0) := by show (rowsMsgPtr a m0, 8 * (rowsMsg a m0).length) = _; rw [e1, e2]; rfl
      rw [hsr]
      exact .inl (hbuf (hB r hr)).2.2.2
  have fm : ∀ {o n : Nat}, o + n ≤ recFrame → o < recFrame → Apart (fr m0 o) n mg.1 mg.2 := fun {o n} h1 h2 ↦ hmg.elim (fb h1 h2) fun e ↦ by
    rw [e]
    have hr1 := H.rsp
    refine .inr ?_
    rw [fr_nat H hA h hSf h2]
    show 8 + 0 ≤ _
    omega
  have hrs : rowsRegions m (rowsMsg a m0).length (leaves a qs).length a.dataBufs.ev a.dataBufs.tb (dom a) =
      [(fr m0 256, 24), (fr m0 1504, codewordBytes), mg, (gp, 8 * (leaves a qs).length)] ++ (CodewordBuf m0.dmem a.data).toList ++ [(fr m0 1576, nttBytes), (a.dataBufs.ev, 8 * (nttEvals (dom a)).length), (a.dataBufs.tb, tableBytes * dom a)] := by
    unfold rowsRegions nttRegions
    rw [hdi, hdx, hcx, hr9, hsi, hcb]
  have hnb : nttBytes = 48 := rfl
  have hcb72 : codewordBytes = 72 := rfl
  have hmem : ∀ r ∈ rowsRegions m (rowsMsg a m0).length (leaves a qs).length a.dataBufs.ev a.dataBufs.tb (dom a), r = (fr m0 256, 24) ∨ r = (fr m0 1504, 72) ∨ r = (fr m0 1576, 48) ∨ r = mg ∨ r ∈ B := fun r hr ↦ by
    rw [hrs, hnb, hcb72] at hr
    simp only [B, rest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ((hr | hr | hr | hr) | hr) | hr | hr | hr
    · exact .inl hr
    · exact .inr (.inl hr)
    · exact .inr (.inr (.inr (.inl hr)))
    · exact .inr (.inr (.inr (.inr (.inl hr))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hr)))))
    · exact .inr (.inr (.inl hr))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hr))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))
  have hlent : Lent S Sr a.ps own m0 m (rowsRegions m (rowsMsg a m0).length (leaves a qs).length a.dataBufs.ev a.dataBufs.tb (dom a)) := fun r hr ↦ by
    have fl : ∀ {o n : Nat}, o + n + 48 ≤ recFrame → NoWrap (fr m0 o) n ∧ ∀ q, InRange (fr m0 o) n q → Mine S a.ps own m0 q ∧ ¬ scratchRet m Sr q := fun ho ↦ ⟨(hfr ho).1, fun q hq ↦ ⟨((hfr ho).2.2 q hq).1, ((hfr ho).2.2 q hq).2.1⟩⟩
    rcases hmem r hr with rfl | rfl | rfl | rfl | hr
    · exact fl (by dsimp only; omega)
    · exact fl (by dsimp only; omega)
    · exact fl (by dsimp only; omega)
    · exact hmg.elim (fun hb ↦ ⟨(hbuf hb).1, (hbuf hb).2.1⟩) fun e ↦ by rw [e]; exact ⟨by show 8 + 0 ≤ 2 ^ 64; decide, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩
    · exact ⟨(hbuf (hB r hr)).1, (hbuf (hB r hr)).2.1⟩
  have hpair : (rowsRegions m (rowsMsg a m0).length (leaves a qs).length a.dataBufs.ev a.dataBufs.tb (dom a)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    rw [hrs, hnb, hcb72]
    have sym : ∀ {r r' : BitVec 64 × Nat}, Apart r.1 r.2 r'.1 r'.2 → Apart r'.1 r'.2 r.1 r.2 := fun h ↦ h.symm
    have fB : ∀ {o n : Nat}, o + n ≤ recFrame → o < recFrame → ∀ r ∈ B, Apart (fr m0 o) n r.1 r.2 := fun h1 h2 r hr ↦ fb h1 h2 (hB r hr)
    have hperm : ([(fr m0 256, 24), (fr m0 1504, 72), (fr m0 1576, 48), mg] ++ B).Perm
        ([(fr m0 256, 24), (fr m0 1504, 72), mg, (gp, 8 * (leaves a qs).length)] ++ (CodewordBuf m0.dmem a.data).toList ++ [(fr m0 1576, 48), (a.dataBufs.ev, 8 * (nttEvals (dom a)).length), (a.dataBufs.tb, tableBytes * dom a)]) :=
      perm_regs _ _ _ _ _ _ _ _
    refine (hperm.pairwise_iff fun h ↦ sym h).mp ?_
    simp only [List.cons_append, List.nil_append]
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨hmB, hBn⟩⟩⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ff (by dsimp only; omega) (by omega)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ff (by dsimp only; omega) (by omega)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fm (by dsimp only; omega) (by omega)
      · exact fB (by dsimp only; omega) (by omega) r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ff (by dsimp only; omega) (by omega)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fm (by dsimp only; omega) (by omega)
      · exact fB (by dsimp only; omega) (by omega) r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact fm (by dsimp only; omega) (by omega)
      · exact fB (by dsimp only; omega) (by omega) r hr
  have hzero : ∀ r ∈ rowsRegions m (rowsMsg a m0).length (leaves a qs).length a.dataBufs.ev a.dataBufs.tb (dom a), r.2 = 0 → r = (8#64, 0) := fun r hr h0 ↦ by
    rcases hmem r hr with rfl | rfl | rfl | rfl | hr
    · exact absurd h0 (Nat.succ_ne_zero 23)
    · exact absurd h0 (Nat.succ_ne_zero 71)
    · exact absurd h0 (Nat.succ_ne_zero 47)
    · exact hmg.elim (fun hb ↦ absurd h0 (Nat.ne_of_gt hb.2.2)) id
    · exact absurd h0 (Nat.ne_of_gt (hB r hr).2.2)
  -- The read-only data.
  have R := R0.sub (ts' := tableRegions runLayersTables) fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, runTables_sub ht, rfl⟩))
  have roIn : ∀ r ∈ ProverAsm.Commit.X64.Rows.rowsRo, ∀ q, InRange r.1 r.2 q → ∃ r' ∈ readOnly, InRange r'.1 r'.2 q := fun r hr q hq ↦ by
    unfold ProverAsm.Commit.X64.Rows.rowsRo at hr
    have mem : ∀ {r'}, r' ∈ recRo → r' ∈ readOnly := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
    rcases List.mem_append.mp hr with hr | hr
    · refine ⟨r, mem ?_, hq⟩
      unfold recRo
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.elim .inl (fun h ↦ .inr (.inl h))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      refine ⟨(addrOf v.1, vtableCall + 8), mem ?_, ?_⟩
      · unfold recRo
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, List.mem_append_left _ (List.mem_append_right _ hv), rfl⟩, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by omega)
  have vsub : ∀ r ∈ vtableRegions (dispatchVtables rowsVtables), r ∈ readOnly := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ (by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    unfold recRo
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), rfl⟩, rfl⟩)))
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ readOnly := List.mem_append_left _ (List.mem_append_right _ (by unfold recRo; simp [tlsIndexRegions]))
  have idx2 : (addrOf scratchTlsIndexLabel, 16) ∈ readOnly := List.mem_append_left _ (List.mem_append_right _ (by unfold recRo; simp [tlsIndexRegions]))
  obtain ⟨-, -, -, -, ⟨hpf, -, htab, -, -, -, hvt, hix1, hix2, -, -⟩, -⟩ := hE.pre
  obtain ⟨-, -, -, -, -, hsx, -, -, -, hdt, hcxa⟩ := hE.jobs
  have hix : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := ⟨hix1, (R0.off _ idx1).1.1, hix2⟩
  have hitd : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ hI.inTaskOff (.inl hx)
  have hit := h.task_now H hitd h8 hSf
  have hcell : Scratches.tbs { sc with lines := lines' } 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
  have hitb : Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := by show sc.tbs 0 + _ = _; rw [htb]
  have eArg : off (rspOf m) 8 = fr m0 0 := by
    rw [h.rsp]
    unfold fr off
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 recFrame = x
    generalize rspOf m0 = y
    show y - (x + 8#64) + 8#64 = y - x + 0#64
    bv_omega
  have arg0 := hfr (o := 0) (n := 8) (by decide)
  have argL : Lent S Sr a.ps own m0 m [(fr m0 0, 8)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨arg0.1, fun q hq ↦ ⟨(arg0.2.2 q hq).1, (arg0.2.2 q hq).2.1⟩⟩
  have res : ∀ q, InRange (fr m0 256) 24 q → scratchRet m0 S q ∧ q ≠ tb + addrOf inTaskDtpoffLabel := fun q hq ↦ ⟨((hfr (o := 256) (n := 24) (by decide)).2.2 q hq).2.2, (h.mine H hS ((hfr (o := 256) (n := 24) (by decide)).2.2 q hq).1).2.2.2.2⟩
  have hP : RowsPre rt Sr σ' T pool wp cell { sc with lines := lines' } (dom a) a.ρ (rowWordsOf a.nLanes) (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) (rowsMsg a m0) (leaves a qs) m := by
    have hru := h.rule H (by decide) (by omega)
    refine ⟨h.df, hru.1, h.rtPre H h8 hSf, h.ready, a.dataBufs.ev, a.dataBufs.tb, hsi ▸ hntt, hdx ▸ hcw', hr8, hcx ▸ hmk, ?_, p1, fun i hi ↦ hr9 ▸ hg.2 i hi, p2, p3, Nat.lt_of_lt_of_le d4 w1, by omega, hdi ▸ (hfr (o := 256) (n := 24) (by decide)).2.1,
      eArg ▸ arg0.2.1, R.tablesAt H h h8 hSf fun t ht ↦ htab t (runTables_sub ht), (R0.sub vsub).vtablesAt H h fun v hv ↦ hvt v (List.mem_append_left _ (List.mem_append_right _ hv)),
      fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H h r) (h.panicSafe H r), hlent.regionsRo H h hS h8 hSf (fun r hr h0 ↦ ?_) hpair R
        (fun t ht ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact runTables_pos u hu) (fun r hr h0 t ht ↦ ?_), hlent.scratchPre H h hS R, hlent.panicFree H h hS h8 hSf hpf.1.1 R,
      hlent.sharedApart H h hS h8 hSf R⟩
    · rw [← eArg] at harg
      exact harg.2
    · obtain rfl := hzero r hr h0
      have hr1 := H.rsp
      refine .inl ?_
      show 8 + 0 ≤ _
      rw [hbase]
      omega
    · obtain rfl := hzero r hr h0
      refine .inr (hI.high t ?_)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, runTables_sub hu, rfl⟩))
  refine ⟨pk, hback, by show 0 < a.nLanes; omega, w1, d6, hmsg, hdx, hsi, hP, ?_⟩
  exact
    { dispatch := (R0.sub (ts' := vtableRegions (dispatchVtables rowsVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) fun r hr ↦ (List.mem_append.mp hr).elim (vsub r) fun hr ↦ by
          obtain rfl := List.mem_singleton.mp hr
          exact idx1).inlineDispatch H h h8 hSf htb hix
      arg := by
        rw [eArg, hdi]
        exact ⟨offStack_of H h h8 hSf arg0.1 (fun q hq ↦ (arg0.2.2 q hq).2.1) (by omega), fun i hi ↦ (argL.now H h hS ⟨_, List.mem_singleton_self _, inRange_lt' hi⟩).1, ff (by decide) (by decide)⟩
      argByte := fun q hq ↦ by
        rw [eArg] at hq
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := argL.now H h hS ⟨_, List.mem_singleton_self _, hq⟩
        refine ⟨?_, n1, fun l hl i hi hin ↦ n6 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin).symm, n4, n2, by rw [hcell]; exact n3, fun hx ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          exact arg0.2.1 i hi
        · rw [hdi] at hx
          exact not_both_of_apart (ff (o := 0) (n := 8) (o' := 256) (n' := 24) (by decide) (by decide)) arg0.1 (hfr (o := 256) (n := 24) (by decide)).1 hq hx
      inTask := by
        rw [hitb]
        exact ⟨hit.1, hit.2.1, hI.inTaskGot, hit.2.2.1, hit.2.2.2.1, by rw [hcell]; exact hit.2.2.2.2, fun hx ↦ (res _ (hdi ▸ hx)).2 rfl⟩
      itArg := fun hx ↦ by
        rw [hitb, eArg] at hx
        exact (argL.now H h hS ⟨_, List.mem_singleton_self _, hx⟩).2.2.2.2.1 rfl
      itArgs := fun ev tb' hn hx ↦ by
        rw [hitb, hr8] at hx
        have ve : ∀ {p q q' : BitVec 64} {n n' : Nat}, VecAt m.dmem p q n → VecAt m.dmem p q' n' → q = q' := fun ⟨_, _, h8, _⟩ ⟨_, _, h8', _⟩ ↦ BitVec.eq_of_toNat_eq ((usize_word h8).symm.trans (usize_word h8'))
        rw [hsi] at hn
        obtain rfl : ev = a.dataBufs.ev := ve hn.1.1 hntt.1.1
        obtain rfl : tb' = a.dataBufs.tb := ve hn.2.1 hntt.2.1
        obtain ⟨r, hr, hin⟩ := hx
        rcases List.mem_append.mp hr with hr | hr
        · exact (hlent.now H h hS ⟨r, hr, hin⟩).2.2.2.2.1 rfl
        · exact (R.free _ ⟨r, hr, hin⟩).2.2.2 rfl
      itRo := fun _ ↦ by rw [hitb]; exact hI.inTaskRo
      ro := fun r hr q hq ↦ by
        obtain ⟨r', hr', hq'⟩ := roIn r hr q hq
        obtain ⟨-, n2, n3, n4, n5, n6⟩ := R0.now H h ⟨r', hr', hq'⟩
        refine ⟨⟨n2, n3, fun l hl i hi hin ↦ (R0.off r' hr').2 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin ▸ hq'), fun hx ↦ n6 (stk_ret H (h.callee_ret H h8 hSf hx)), n4, by rw [hcell]; exact n5,
          fun hx ↦ n6 (res q (hdi ▸ hx)).1⟩, fun e ↦ ?_⟩
        rw [hitb] at e
        exact (R0.free _ ⟨r', hr', hq'⟩).2.2.2 e
      record := hdx ▸ (hfr (o := 1504) (n := codewordBytes) (by decide)).2.1
      inTaskIndex := R0.tlsIndexAt H h idx1 hix
      scratchIndex := R0.tlsIndexAt H h idx2 hsx
      dtpoff := hdt
      cxa := hcxa
      size := by
        have : (leaves a qs).length * rowWordsOf a.nLanes ≤ 2 ^ 28 * 64 := Nat.mul_le_mul (by omega) w2
        omega
      few := by omega
      dim := d1
      fits := by
        have : rowWordsOf a.nLanes * 2 ^ dom a ≤ 64 * 2 ^ 28 := Nat.mul_le_mul w2 p5
        omega
      subBlocks := fun h1 deep hd ↦ by
        rw [hdx] at h1 hd ⊢
        obtain ⟨b1, -, hb⟩ := hback
        have e1 := (usize_word hd).symm.trans (usize_word b1)
        refine ⟨by rw [e1]; exact subBlock_small w2, dom a, Nat.sub_le _ _, ?_⟩
        rcases hb with h0 | ⟨-, h0⟩ | ⟨h0, -⟩
        · exact absurd ((usize_word h0).symm.trans (usize_word h1)) (by decide)
        · rw [usize_word h0, Nat.mul_comm]
        · exact absurd ((usize_word h0).symm.trans (usize_word h1)) (by decide) }

end

end

end ProverAsm.Whir.Rec.OpenFirst
