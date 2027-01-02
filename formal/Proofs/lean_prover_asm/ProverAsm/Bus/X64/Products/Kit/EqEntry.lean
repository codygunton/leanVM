module

public import ProverAsm.Bus.X64.Products.Kit.EqTable
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Model.Hints.Dlog
import ProverAsm.Heavy

/-!
# What the entry of `prove_products_with` gives to `eq_table`

- `eqEntry_of`: the read-only data of `eq_table` and of its job, from `ProductsCall`.
- `depth_le`: the depth of the trees.
- `eq_table_abort`: `eq_table` from the placed code and the library's contracts: for few threads its one other end is a refused allocation.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText
open ProverX64V3Clmul.Mle.EvalPar (calleeStack claimStack)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}

omit [Kraken.Labels] in
theorem eqConsts_sub : ∀ t ∈ eqConsts, t ∈ productsRodata := fun t ht ↦ by
  simp only [eqConsts, productsRodata, List.mem_cons, List.mem_append] at ht ⊢
  tauto

theorem eqTables_sub : ∀ r ∈ tableRegions eqConsts, r ∈ tableRegions productsRodata := fun _ hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact List.mem_map.mpr ⟨t, eqConsts_sub t ht, rfl⟩

theorem eqVt_sub : ∀ r ∈ vtableRegions (dispatchVtables fillEqVtables), r ∈ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)) := fun _ hr ↦ by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩, rfl⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}

/-- The vtable of `eq_table`'s job at the entry. -/
theorem eqVt_ro (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) : RoAt S σ T pool wp tb cell sc (taken g) (written g m0) m0 (vtableRegions (dispatchVtables fillEqVtables)) := by
  obtain ⟨hR, hS, hP⟩ := hC.vtables
  refine ⟨fun r hr ↦ (hS r (eqVt_sub r hr)).1, fun r hr ↦ (hR.2.1 r (eqVt_sub r hr)).1, fun q ⟨r, hr, hin⟩ ↦ ?_⟩
  have hr' := eqVt_sub r hr
  have hx := hC.vtablesOff q ⟨r, hr', hin⟩
  obtain ⟨h1, h2⟩ := (hS r hr').2 _ hin
  rw [eq_add_off] at h1 h2
  have hw := (hR.2.1 r hr').1.1
  refine ⟨h1, ?_, ⟨h2, fun hT hl ↦ hx (.inr (hl.elim (fun hl ↦ .inr ⟨hT, hl⟩) fun ⟨i, _, hi, hq⟩ ↦ .inl ⟨i, hi, .inr hq⟩))⟩, ?_⟩
  · rintro ⟨r', hr2, hin'⟩
    rcases List.mem_append.mp hr2 with hr2 | hr2
    · exact hP q ⟨r', hr2, hin'⟩ ⟨r, hr', hin⟩
    · have hm := List.mem_append_left [(tb + addrOf inTaskDtpoffLabel, 1)] (written_mem.mp hr2)
      exact not_both_of_apart (hR.2.2 r hr' r' hm) hw (hR.1.1 r' hm).1.1 hin hin'
  · rintro rfl
    have hm : (tb + addrOf inTaskDtpoffLabel, 1) ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
    exact not_both_of_apart (hR.2.2 r hr' _ hm) hw (hR.1.1 _ hm).1.1 hin (inRange_self Nat.one_pos)

/-- **What the entry says of the data of `eq_table`.** -/
theorem eqEntry_of (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) : EqEntry S σ T pool wp tb cell sc (taken g) (written g m0) m0 := by
  have hR := call_regions hC
  have hV := hC.vtables.1
  have hro := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have hvt := eqVt_ro hC
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hT, -⟩, hvs, hpf, -, -, -, -, ⟨-, -, -, hsh, hst, -⟩, htm, htw, -⟩ := hC.pre
  rw [hC.tbs] at hsh hst
  have hti : (tb + addrOf inTaskDtpoffLabel, 1) ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := by
    simp only [List.mem_append, List.mem_singleton, true_or, or_true]
  have htl : (addrOf inTaskTlsIndexLabel, 16) ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have self : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := inRange_self Nat.one_pos
  exact {
    tbs := hC.tbs
    task := by
      refine ⟨fun hx ↦ (hsh _ (.inl hx)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ hti), self⟩, (hR.1 _ hti).2.2, fun h2 hx ↦ ?_⟩
      have := (hst h2 _ hx).2.2.2.2 _ (List.mem_append_left _ hti) self
      simp only [List.mem_append, tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at this
      rcases this with (⟨-, h⟩ | ⟨-, h⟩) | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · obtain ⟨t, ht, h⟩ := List.mem_map.mp h
        have hl : ∀ t ∈ productsRodata, t.2.length ≠ 1 := by decide +kernel
        exact hl t ht (congrArg Prod.snd h)
    ro := (hvt.append (hro.sub fun _ hr ↦ List.mem_append_left _ (List.mem_append_left _ hr))).append (hro.sub fun _ hr ↦ List.mem_append_right _ (eqTables_sub _ hr))
    offPool := fun q ⟨r, hr, hin⟩ hx ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact hC.vtablesOff q ⟨r, eqVt_sub r hr, hin⟩ hx
        · exact (hsh q hx).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))), hin⟩
      · exact (hsh q hx).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_right _ (eqTables_sub r hr)), hin⟩
    got := fun t ht ↦ by
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact (hV.2.1 t (eqVt_sub t ht)).2.2
        · rw [List.mem_singleton.mp ht]
          exact (hR.1 _ htl).2.2
      · exact hC.constants.2.2 t (eqTables_sub t ht)
    tables := fun t ht ↦ hT t (eqConsts_sub t ht)
    vt := fun v hv ↦ hvs v (List.mem_append_right _ hv)
    tls := ⟨htm, (hR.1 _ htl).1.1, htw⟩
    panic := hpf.1.1
    few := hC.threads }

omit [Host] in
/-- **The depth of the trees is at most `60`**: the leaves are in memory. -/
theorem depth_le [Kraken.Labels] (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) : g.D ≤ 60 := by
  have hw := (hC.pre.2.2.2.2.2.1 0).1.1.1.2.1
  unfold NoWrap at hw
  rw [hC.pre.2.2.2.2.2.2.2.1]
  exact ProverAsm.Model.Hints.log2Ceil_le (by omega)

/-- **`eq_table` from the placed code and the library's contracts.** -/
theorem eq_table_abort {S0 Sw off : Nat} (hB : BusCalls rt S0 Sw tb cell off) (hb : rt.budget = S0) : EqTableAbort rt (calleeStack S0) tb cell off := by
  intro X htb hcell hoff hT S σ lines D r m hm
  have hl := hB.list
  have hC := hB.contracts
  have hw := hB.worker
  obtain ⟨-, -, -, -, -, -, hmal, -, -, -, hfree, -, htls, hplt, -⟩ := hC.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hl (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨ke, he⟩ := at_ 3 (b := 24) (F := ProverX64V3Clmul.Field.MultilinearEqTable.code) rfl rfl
  obtain ⟨kf, hf⟩ := at_ 3 (b := 27) (F := ProverX64V3Clmul.Field.MultilinearFillEqTable.code) rfl rfl
  obtain ⟨kd, hd⟩ := at_ 3 (b := 26) (F := ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code) rfl rfl
  obtain ⟨kj, hj⟩ := at_ 8 (b := 4) (F := ProverX64V3Clmul.Pool.Closure0Closure02.code) rfl rfl
  have hdr := hC.2.1 (claimStack S0) (by unfold claimStack; omega) (by unfold claimStack; omega)
  refine (ProverX64V3Clmul.Mle.EvalPar.eqTable_named_libc he hf hd hj (by omega) hmal hfree htls hplt hdr htb hcell hoff S σ lines D r m hm).mono fun st h ↦ h.imp_right fun h ↦ ?_
  cases h.named hT with
  | lib mem at_ _ =>
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact .of_raw at_.1 at_.2.1 at_.2.2
  | sub mem => exact absurd mem List.not_mem_nil
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

end

end

#guard_axioms eqEntry_of
#guard_axioms depth_le
#guard_axioms eq_table_abort

end ProverAsm.Bus.X64.Products.Kit
