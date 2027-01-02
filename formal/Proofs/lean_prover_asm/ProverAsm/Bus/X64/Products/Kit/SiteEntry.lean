module

public import ProverAsm.Bus.X64.Products.Kit.Site
public import ProverAsm.Bus.X64.Products.Kit.Entry
import ProverAsm.Heavy

/-!
# What a dispatch inlined in `prove_products_with` takes from its entry

`siteHome_of`: the call's precondition gives `SiteHome` for each of its jobs' vtables. `own_free`: a claim may write a byte of a block that the body holds.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Products.RowText

public section

/-- **The sites' conditions at the entry.** -/
theorem siteHome_of [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) {v : Label × Label} (hv : v ∈ gkrVtables) : SiteHome S σ T pool wp tb cell sc (taken g) (written g m0) m0 v.1 := by
  have hR := call_regions hC
  have htb := hC.tbs
  have hoff := hC.vtablesOff
  have hkt := hC.constants.2.1
  obtain ⟨⟨hr0, hr1, hr2⟩, hsafe, hscr⟩ := hC.vtables
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpf, -, -, -, -, ⟨-, -, -, hshared, hthr, -⟩, -, -, -⟩ := hC.pre
  rw [htb] at hshared hthr
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by simp [InRange]
  have hti : (tb + addrOf inTaskDtpoffLabel, 1) ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hvt : (addrOf v.1, vtableCall + 8) ∈ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)) :=
    List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, List.mem_append_left _ hv, rfl⟩, rfl⟩
  have hin : ∀ q, InRegions [(addrOf v.1, vtableCall + 8)] q → InRange (addrOf v.1) (vtableCall + 8) q := fun q ⟨r, hr, hq⟩ ↦ by rwa [List.mem_singleton.mp hr] at hq
  exact
    { reads := fun hx ↦ (hshared _ (.inl hx)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ hti), hself⟩
      thread := fun hT hx ↦ by
        have := (hthr hT _ hx).2.2.2.2 _ (List.mem_append_left _ hti) hself
        rcases List.mem_append.mp this with h | h
        · rcases List.mem_append.mp h with h | h
          · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at h
            exact absurd h.2 (by decide)
          · simp only [List.mem_singleton, Prod.mk.injEq] at h
            exact absurd h.2 (by decide)
        · exact hkt ⟨_, h, hself⟩
      got := (hR.1 _ hti).2.2
      gpc := hpf.1.1
      ro :=
        { map := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (hsafe _ hvt).1
          off := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (hr1 _ hvt).1
          free := fun q hq ↦ by
            have hq := hin q hq
            have h1 := (hsafe _ hvt).2 _ hq
            rw [eq_add_off] at h1
            have ne : ∀ r ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)], ¬ InRange r.1 r.2 q := fun r hr hx ↦
              not_both_of_apart (hr2 _ hvt r hr) (hr1 _ hvt).1.1 (hr0.1 _ hr).1.1 hq hx
            refine ⟨h1.1, fun ⟨r, hr, hx⟩ ↦ ?_, ⟨h1.2, fun hT hx ↦ ?_⟩, fun e ↦ ne _ (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [e]; exact hself)⟩
            · rcases List.mem_append.mp hr with hr | hr
              · exact hscr q ⟨r, hr, hx⟩ ⟨_, hvt, hq⟩
              · exact ne r (List.mem_append_left _ (written_mem.mp hr)) hx
            · refine hoff q ⟨_, hvt, hq⟩ (.inr ?_)
              exact hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hx⟩ ↦ .inl ⟨i, hi, .inr hx⟩ }
      roPool := fun q hq ↦ hoff q ⟨_, hvt, hin q hq⟩ }

/-- **A byte of a held block** is off the stack and none that the site or the pool's threads only read. -/
theorem own_free [Kraken.Labels] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
    {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {vt : Label} {q : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S)
    {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : ¬ scratchRet (topOf m0 m) (3072 + (Sd + drainFrame + 8)) q ∧ ¬ ReadOnly cell vt q := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  refine ⟨fun hx ↦ h.own_stk H hb hq (H.stkR.mpr ?_), fun hx ↦ ?_⟩
  · have := (top_stk H hS).mp hx
    omega
  have src : (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q → False := fun a1 a2 a3 ↦ by
    rcases h.own_src hb hq with (hy | hy | ⟨i, hi, hy⟩) | hy
    · exact a2 hy
    · exact not_none_of_some a1 hy
    · exact a3 (inl_reg (line_region hi hy))
    · exact a3 (inr_reg (inr_reg hy))
  rcases hx with hx | hx | hx | hx
  · exact h.own_pool H hb hq (.inl (.inr (hx.imp_right (.imp_right .inl))))
  · obtain ⟨-, a2, -, a4⟩ := H.threadRo hT q hx
    exact src ((H.start hT).1 q (.inr hx)) a2 a4
  · have hv : InRegions [(addrOf vt, vtableCall + 8)] q := ⟨_, List.mem_singleton.mpr rfl, BarFix.sub hx (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
    obtain ⟨a1, a2, -, -⟩ := V.ro.free q hv
    obtain ⟨r, hr, hin⟩ := hv
    exact src (BarFix.mapped (V.ro.map r hr) hin) a1 a2
  · exact h.own_pool H hb hq (.inl (.inr (.inr (.inr (.inr hx)))))

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.siteHome_of
#guard_axioms ProverAsm.Bus.X64.Products.Kit.own_free
