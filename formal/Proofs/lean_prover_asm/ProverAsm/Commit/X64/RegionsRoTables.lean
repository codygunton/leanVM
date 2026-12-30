module

public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# What `RegionsRo` drops of `Regions`, and what it still refuses

- **`regions_iff_ro`**: `Regions` of a list with the tables in it is `RegionsRo` and that the tables are pairwise apart. So `RegionsRo` drops this one fact;
- **`tables_agree`**: two tables that hold their bytes in one memory (`TablesAt`) have the same byte at each address in both. This is why the shared bytes need no clause of their own;
- `RegionsRo.not_shared`: a writable region shares no byte with a table, and `RegionsRo.not_shared_rw`: two writable regions share none.
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {A B rs ts : List (BitVec 64 × Nat)}

/-- **`RegionsRo` is `Regions` without the tables' own apartness.** -/
theorem regions_iff_ro : Regions σ m S (A ++ ts ++ B) ↔ RegionsRo σ m S (A ++ B) ts ∧ ts.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  constructor
  · rintro ⟨hall, hpw⟩
    obtain ⟨hAt, hB, hAtB⟩ := List.pairwise_append.mp hpw
    obtain ⟨hA, ht, hAT⟩ := List.pairwise_append.mp hAt
    refine ⟨⟨⟨fun r hr ↦ hall r ?_, List.pairwise_append.mpr ⟨hA, hB, fun a ha b hb ↦ hAtB a (List.mem_append_left _ ha) b hb⟩⟩,
      fun t h ↦ hall t (List.mem_append_left _ (List.mem_append_right _ h)), fun t h r hr ↦ ?_⟩, ht⟩
    · exact (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    · exact (List.mem_append.mp hr).elim (fun hr ↦ ProverAsm.Commit.X64.Apart.symm (hAT r hr t h)) (hAtB t (List.mem_append_right _ h) r)
  · rintro ⟨h, ht⟩
    obtain ⟨hA, hB, hAB⟩ := List.pairwise_append.mp h.pw
    refine ⟨fun r hr ↦ h.entry ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hA, ht, fun a ha t htt ↦
      h.cross' (List.mem_append_left _ ha) htt⟩, hB, fun r hr b hb ↦ ?_⟩⟩
    · simp only [List.mem_append] at hr ⊢
      rcases hr with (h | h) | h <;> simp only [h, true_or, or_true]
    · exact (List.mem_append.mp hr).elim (fun hr ↦ hAB r hr b hb) fun hr ↦ h.cross hr (List.mem_append_right _ hb)

/-- All apart is enough, the tables between the others. -/
theorem RegionsRo.of_mid {X V R : List (BitVec 64 × Nat)} (h : Regions σ m S (X ++ ts ++ V ++ R)) :
    RegionsRo σ m S (X ++ V ++ R) ts := by
  rw [List.append_assoc] at h ⊢
  exact (regions_iff_ro.mp h).1

/-- **Two tables in one memory have the same byte at each address in both.** -/
theorem tables_agree {T : List (Label × List UInt8)} (h : TablesAt m S T) {t t' : Label × List UInt8} (ht : t ∈ T) (ht' : t' ∈ T) :
    ∀ x, (addrOf t.1).toNat ≤ x → x < (addrOf t.1).toNat + t.2.length → (addrOf t'.1).toNat ≤ x → x < (addrOf t'.1).toNat + t'.2.length →
      t.2[x - (addrOf t.1).toNat]? = t'.2[x - (addrOf t'.1).toNat]? := by
  intro x h1 h2 h3 h4
  have at_ : ∀ {t : Label × List UInt8}, t ∈ T → (addrOf t.1).toNat ≤ x → x < (addrOf t.1).toNat + t.2.length →
      m.dmem.get? (BitVec.ofNat 64 x) = t.2[x - (addrOf t.1).toNat]? := fun {t} ht h1 h2 ↦ by
    have hi : x - (addrOf t.1).toNat < t.2.length := by omega
    have hx : BitVec.ofNat 64 x = addrOf t.1 + BitVec.ofNat 64 (x - (addrOf t.1).toNat) := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [hx, List.getElem?_eq_getElem hi]
    exact (h t ht).1.1 _ hi
  exact (at_ ht h1 h2).symm.trans (at_ ht' h3 h4)

omit [Kraken.Labels] in
private theorem not_both {a a' q : BitVec 64} {n n' : Nat} (h : NoWrap a n) (h' : NoWrap a' n') (hap : Apart a n a' n') (hq : InRange a n q)
    (hq' : InRange a' n' q) : False := by
  unfold InRange at hq hq'
  unfold NoWrap at h h'
  unfold Apart at hap
  rw [BitVec.toNat_sub] at hq hq'
  have := q.isLt
  have := a.isLt
  have := a'.isLt
  omega

/-- **No byte is in a writable region and in a table.** -/
theorem RegionsRo.not_shared (h : RegionsRo σ m S rs ts) {r t : BitVec 64 × Nat} (hr : r ∈ rs) (ht : t ∈ ts) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRange t.1 t.2 q :=
  not_both (h.1.1 r hr).1.1 (h.2.1 t ht).1.1 (h.cross' hr ht) hq

/-- **No byte is in two writable regions**, `r` before `r'` in the list. -/
theorem RegionsRo.not_shared_rw (h : RegionsRo σ m S rs ts) {r r' : BitVec 64 × Nat} (hs : [r, r'].Sublist rs) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRange r'.1 r'.2 q :=
  not_both (h.1.1 r (hs.subset List.mem_cons_self)).1.1 (h.1.1 r' (hs.subset (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
    ((List.pairwise_cons.mp (h.pw.sublist hs)).1 r' List.mem_cons_self) hq

end

end ProverAsm.Statement.Commit.X64

#guard_axioms ProverAsm.Statement.Commit.X64.regions_iff_ro
#guard_axioms ProverAsm.Statement.Commit.X64.tables_agree
#guard_axioms ProverAsm.Statement.Commit.X64.RegionsRo.not_shared
#guard_axioms ProverAsm.Statement.Commit.X64.RegionsRo.not_shared_rw
