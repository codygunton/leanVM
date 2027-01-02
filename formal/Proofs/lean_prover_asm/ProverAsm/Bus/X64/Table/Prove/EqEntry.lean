module

public import ProverAsm.Bus.X64.BodyKit.EqTable
public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# What the entry of `table_sumcheck::prove` gives to `eq_table`

- `Entry.eqEntry`: the read-only data of `eq_table` and of its job.
- `Entry.zeta_area`: the bus's point, as `eq_table` asks it.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Mle.FillTab (mleDisp)

public section

theorem eqConsts_sub : ∀ t ∈ eqConsts, t ∈ tableRodata := fun t ht ↦ by
  simp only [eqConsts, tableRodata, tableConsts, List.mem_cons, List.mem_append] at ht ⊢
  tauto

variable [Kraken.Labels] {c : TCall}

theorem eqRo_sub : ∀ r ∈ eqRo, r ∈ consts := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩, rfl⟩))
    · rw [List.mem_singleton.mp hr]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, eqConsts_sub t ht, rfl⟩)))

/-- No byte of a region of the call is one that a dispatch reads or that is a thread's own. -/
theorem Entry.off_shared (he : Entry c) {ts : List (BitVec 64 × Nat)} (h : ∀ r ∈ ts, r ∈ rwAll c ++ consts) : OffPool c.σ c.T c.pool c.wp c.cell c.sc c.m0 ts := fun q hq hx ↦
  (he.shared.2.2.2.1 q hx).2.2.2 (in_of (fun r hr ↦ List.mem_append_right _ (h r hr)) hq)

/-- No byte that only the threads' code reads is one of a region that the call may write or that is an input. -/
theorem Entry.off_threads (he : Entry c) {r : BitVec 64 × Nat} (h : r ∈ rwAll c) (h2 : 2 ≤ c.T) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ ThreadRo q := fun hx ↦
  he.regions.not_ro h hq ((he.shared.2.2.2.2.1 h2 q hx).2.2.2.2 r (List.mem_append_left _ h) hq)

/-- **What the entry says of the data of `eq_table`.** -/
theorem Entry.eqEntry (he : Entry c) : EqEntry c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 := by
  have R := he.regions
  have self : InRange (c.tb + addrOf inTaskDtpoffLabel) 1 (c.tb + addrOf inTaskDtpoffLabel) := inRange_self Nat.one_pos
  have hin := task_in (c := c)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hV, hP, -, -, -, -, -, ht, -, -⟩ := he.pre
  exact {
    tbs := he.tbs
    task := ⟨fun hx ↦ (he.shared.2.2.2.1 _ (.inl hx)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ hin), self⟩, (R.entry (List.mem_append_left _ hin)).2.2, fun h2 ↦ he.off_threads hin h2 self⟩
    ro := he.ro.sub fun r hr ↦ List.mem_append_right _ (eqRo_sub r hr)
    offPool := he.off_shared fun r hr ↦ List.mem_append_right _ (eqRo_sub r hr)
    got := fun r hr ↦ (R.entry (List.mem_append_right _ (eqRo_sub r hr))).2.2
    tables := fun t ht ↦ hT.1 t (eqConsts_sub t ht)
    vt := fun v hv ↦ hV v (List.mem_append_right _ hv)
    tls := ht
    panic := hP.1.1
    few := he.threads }

/-- **The bus's point** is off all that the dispatch inside `eq_table` shares. -/
theorem Entry.zeta_area (he : Entry c) (H : HomeC c) {Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c (depth c.m0 + 8) σ' lines own m)
    (hSr : Sr + 3840 + 112 ≤ c.S) {n : Nat} (hn : n ≤ c.a.zeta.length) :
    ProverX64V3Clmul.Mle.FillTab.Area Sr σ' (mleDisp c.T c.pool c.wp c.cell { c.sc with lines := lines } σ'.thr) lines m (reg c.m0 .rdx) (24 * n) := by
  have hm : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ inputs c := List.mem_append_left _ (.tail _ (.head _))
  have hreg : c.a.regions c.m0 = c.a.written c.m0 ++ inputs c := List.append_assoc ..
  have hr : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ rwAll c := List.mem_append_left _ (by rw [hreg]; exact List.mem_append_right _ hm)
  have R := he.regions
  refine ro_area (r := (reg c.m0 .rdx, 24 * c.a.zeta.length)) H he.eqEntry hk hSr (he.ro.sub fun r hx ↦ List.mem_append_left _ (List.mem_singleton.mp hx ▸ hm)) (he.off_shared fun r hx ↦ List.mem_append_left _ (List.mem_singleton.mp hx ▸ hr)) ?_ ?_
    (List.mem_singleton_self _) (R.entry (List.mem_append_left _ hr)).2.2 (Nat.mul_le_mul_left _ hn)
  · rintro q ⟨r, hx, hq⟩ ⟨t, ht, hq'⟩
    obtain rfl := List.mem_singleton.mp hx
    have ht := eqRo_sub t ht
    exact not_both_of_apart (R.cross ht hr) (R.entry (List.mem_append_right _ ht)).1.1 (R.entry (List.mem_append_left _ hr)).1.1 hq' hq
  · rintro h2 q ⟨r, hx, hq⟩
    obtain rfl := List.mem_singleton.mp hx
    exact he.off_threads hr h2 hq

end

#guard_axioms Entry.eqEntry
#guard_axioms Entry.zeta_area

end ProverAsm.Bus.X64.Table.Prove
