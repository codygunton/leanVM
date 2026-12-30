module

public import ProverAsm.Runtime.X64.LinkedAddrs
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
import ProverAsm.Heavy

/-!
# The linked-file premises of `prove_published`, from a checked layout

Each conclusion is the body of a premise, on the host `mkX64HostExt spec lay X hX`:

| lemma | the body of |
| --- | --- |
| `execLink_of_layout` | `ExecLink` |
| `objects_of_layout` | the fields `align`, `noWrap`, `got`, `gotOff`, `tlsOff`, and the statics' part of `off`, of `ExecOnlyAt` |
| `layoutSecs_of_layout` | `LayoutSecs` |
| `commitLink_of_layout` | `CommitLink`; `regions_apart` gives `BuildLink`, `span_noWrap` the two `NoWrap`s of `ProveLink` |

**Where the linker merged the shuffle tables of `run_layers`** (`.LCPI635_0`, `.LCPI636_0`), `CommitLink` is false
(`commitLink_not`), and so is the precondition of `commit_keeping` itself (`commitPre_not`).

`table_bytes`: an accepted file has the bytes of each read-only table at the table's address.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The facts on the names of the lists of `I` and `J`** that `objects_of_layout` needs. -/
structure ObjectNames (I J : Image) : Prop where
  got : ∀ r ∈ roRg J, ∀ g ∈ gotRg runtimeSyms, r.1 ≠ g.1
  statics : ∀ r ∈ roRg J, ∀ w ∈ stRg I, r.1 ≠ w.1
  gotOff : ∀ r ∈ roRg J, ∀ g ∈ gotRg (I.got ++ I.weak), r.1 ≠ g.1
  tls : ∀ r ∈ tlsRg I, ∀ g ∈ roRg J, r.1 ≠ g.1

/-- The regions of `CommitLink`, by name. -/
def commitNames : List (Label × Nat) :=
  commitTables.map (fun t ↦ (t.1, t.2.length)) ++ dispatchVtables (commitVtables ++ transformVtables) ++
    [(ProverAsm.Statement.Keccak.rcLabel, 192)] ++ [(startVtableLabel, 32), (handleVtableLabel, 40)]

/-- The body of `CommitLink`. -/
def CommitApart [Kraken.Labels] : Prop :=
  (((tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables))) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) ++
    [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2

end

public section

/-! ## Merged tables -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
private theorem shuffles_sub : [(".LCPI635_0", layersShuffleBytes), (".LCPI636_0", layersShuffleBytes)].Sublist
    commitTables := by
  refine .trans ?_ (List.sublist_append_right standardTables transformTables)
  refine .trans ?_ (List.sublist_append_left runLayersTables _)
  refine .trans ?_ (List.sublist_append_right twiddleTables _)
  exact .cons_cons _ (.cons_cons _ (List.nil_sublist _))

private theorem tables_not (he : addrOf ".LCPI635_0" = addrOf ".LCPI636_0") :
    ¬ (tableRegions commitTables).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := fun h ↦ by
  have hp := h.sublist (shuffles_sub.map fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length))
  have ha := (List.pairwise_cons.mp hp).1 _ List.mem_cons_self
  have h0 : 0 < layersShuffleBytes.length := by decide +kernel
  change (addrOf ".LCPI635_0").toNat + layersShuffleBytes.length ≤ (addrOf ".LCPI636_0").toNat ∨
    (addrOf ".LCPI636_0").toNat + layersShuffleBytes.length ≤ (addrOf ".LCPI635_0").toNat at ha
  rw [he] at ha
  omega

/-- **`CommitLink` is false where the linker merged two shuffle tables.** -/
theorem commitLink_not (he : addrOf ".LCPI635_0" = addrOf ".LCPI636_0") : ¬ CommitApart := fun h ↦
  tables_not he (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp h).1).1).1

/-- **So is the precondition of `commit_keeping`**, for every state. -/
theorem commitPre_not (he : addrOf ".LCPI635_0" = addrOf ".LCPI636_0") {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {loc : CommitLoc} {msg : List _}
    {m : MachineData} : ¬ CommitPre rt S σ T pool wp cell sc loc msg m := fun h ↦ by
  unfold CommitPre at h
  dsimp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := h
  have h1 := (List.pairwise_append.mp (List.pairwise_append.mp hr.2).1).1
  exact tables_not he (List.pairwise_append.mp h1).2.1

end

/-! ## From the layout -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The body of `CommitLink`**: each of its objects is in a section of its own. -/
theorem commitLink_of_layout (hX : lay.structuralOkExt spec X = true)
    (hs : ∀ p ∈ commitNames, Span spec lay X p.1 p.2) :
    letI : Host := mkX64HostExt spec lay X hX
    CommitApart := by
  letI : Host := mkX64HostExt spec lay X hX
  have hn : (commitNames.map Prod.fst).Nodup := by decide +kernel
  have h := regions_pairwise hX hs hn
  unfold CommitApart
  have e : (((tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables))) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) ++
      [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)) =
      commitNames.map fun p ↦ (addrOf p.1, p.2) := by
    simp only [commitNames, tableRegions, vtableRegions, List.map_append, List.map_map]
    rfl
  rw [e]
  exact h

/-- **The body of `ExecLink`**, for std's path error `p` and `TABLE` `t`. The two addresses are premises on the layout's
numbers. -/
theorem execLink_of_layout (hX : lay.structuralOkExt spec X = true) {p t : Label} {a b : Nat}
    (hp : headAddr (lay.rawSectionsExt spec X) p = some a) (ha : 0 < a)
    (ht : headAddr (lay.rawSectionsExt spec X) t = some b) (hb : 0 < b) (h8 : b % 8 = 0) :
    letI : Host := mkX64HostExt spec lay X hX
    addrOf p ≠ 0 ∧ (addrOf t).toNat % 8 = 0 ∧ 0 < (addrOf t).toNat := by
  have e1 := headAddr_addr hX hp
  have e2 := headAddr_addr hX ht
  refine ⟨fun h ↦ ?_, by rw [e2]; exact h8, by rw [e2]; exact hb⟩
  rw [h] at e1
  exact absurd e1 (Nat.ne_of_lt ha)

/-- **The body of `LayoutSecs`** for the layout's own sizes and sections, the labels `lp` (the prefix), `lq`
(`KECCAK_HEAD`) and `lv` (`String`'s `fmt::Write` table). -/
theorem layoutSecs_of_layout (hX : lay.structuralOkExt spec X = true) {lp lq lv : Label} {a b : Nat}
    (hp : Span spec lay X lp 0) (hq : Span spec lay X lq 288) (hv : Span spec lay X lv 32)
    (ha : headAddr (lay.rawSectionsExt spec X) lp = some a) (h0 : 0 < a)
    (hb : headAddr (lay.rawSectionsExt spec X) lq = some b) (h0' : 0 < b) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ p q v, flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true ∧
      p ∈ lay.sortedSectionsExt spec X ∧ q ∈ lay.sortedSectionsExt spec X ∧ v ∈ lay.sortedSectionsExt spec X ∧
      Kraken.label! lp = Int64.ofNat p.vaddr ∧ Kraken.label! lq = Int64.ofNat q.vaddr ∧
      Kraken.label! lv = Int64.ofNat v.vaddr ∧ 0 < p.vaddr ∧ 0 < q.vaddr ∧ 288 ≤ q.byteLen ∧ 32 ≤ v.byteLen := by
  obtain ⟨p, p1, ⟨_, p2⟩, -⟩ := hp
  obtain ⟨q, q1, ⟨_, q2⟩, q3⟩ := hq
  obtain ⟨v, v1, ⟨_, v2⟩, v3⟩ := hv
  have e1 := (section_addr hX p1 p2).symm.trans (headAddr_addr hX ha)
  have e2 := (section_addr hX q1 q2).symm.trans (headAddr_addr hX hb)
  exact ⟨p, q, v, sections_ok hX, (mem_sortByVaddr _ _).mpr p1, (mem_sortByVaddr _ _).mpr q1,
    (mem_sortByVaddr _ _).mpr v1, X64ElfLayout.structuralOkExt_label hX p1 p2,
    X64ElfLayout.structuralOkExt_label hX q1 q2, X64ElfLayout.structuralOkExt_label hX v1 v2, by omega, by omega, q3, v3⟩

/-- **What `ExecOnlyAt` asks of the linked file**, for the read-only objects of `J` beside the image `I`. Its other
fields speak of the memory, the runtime, the call's objects and the thread-locals. -/
theorem objects_of_layout (hX : lay.structuralOkExt spec X = true) {I J : Image} (N : ObjectNames I J)
    (hJ : ∀ r ∈ roRg J, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hI : ∀ r ∈ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hr : ∀ l ∈ runtimeSyms, Span spec lay X (gotLabel l) 8)
    (ha : ∀ a ∈ J.aligns, ∃ v, headAddr (lay.rawSectionsExt spec X) a.1 = some v ∧ v % a.2 = 0) :
    letI : Host := mkX64HostExt spec lay X hX
    (∀ a ∈ J.aligns, (addrOf a.1).toNat % a.2 = 0) ∧ (∀ r ∈ J.readOnly, NoWrap r.1 r.2) ∧
      (∀ r ∈ J.readOnly, GotApart r.1 r.2) ∧
      (∀ r ∈ J.readOnly, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) ∧
      (∀ r ∈ J.readOnly, ∀ l ∈ I.got ++ I.weak, Apart r.1 r.2 (gotAddr l) 8) ∧
      ∀ l ∈ I.tls, ∀ r ∈ J.readOnly, Apart (addrOf l) 16 r.1 r.2 := by
  letI : Host := mkX64HostExt spec lay X hX
  refine ⟨fun a h ↦ ?_, fun r h ↦ ?_, fun r h ↦ ?_, fun r h w hw q hq ↦ ?_, fun r h l hl ↦ ?_, fun l hl r h ↦ ?_⟩
  · obtain ⟨v, hv, hm⟩ := ha a h
    rw [headAddr_addr hX hv]
    exact hm
  all_goals obtain ⟨g, hg, rfl⟩ := readOnly_at h
  all_goals have fg := span_fits hX (hJ g hg)
  · exact Rg.at_noWrap fg
  · refine Rg.gotApart fg fun s hs ↦ ?_
    have hs' : Span spec lay X s.1 (s.2.1 + s.2.2) := by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      exact hr l hl
    exact ⟨span_fits hX hs', span_off hX (hJ g hg) hs' (.inl (N.got g hg s hs))⟩
  · obtain ⟨g', hg', rfl⟩ := writable_at hw
    have hs := hI g' (List.mem_append_right _ hg')
    exact Rg.not_both fg (span_fits hX hs) (span_off hX (hJ g hg) hs (.inl (N.statics g hg g' hg'))) hq
  · have hl' : (gotLabel l, 0, 8) ∈ gotRg (I.got ++ I.weak) := List.mem_map.mpr ⟨l, hl, rfl⟩
    have hs := hI _ (List.mem_append_left _ (List.mem_append_left _ hl'))
    have := Rg.at_apart fg (span_fits hX hs) (span_off hX (hJ g hg) hs (.inl (N.gotOff g hg _ hl')))
    rwa [Rg.at_zero (gotLabel l)] at this
  · have hl' : (l, 0, 16) ∈ tlsRg I := List.mem_map.mpr ⟨l, hl, rfl⟩
    have hs := hI _ (List.mem_append_left _ (List.mem_append_right _ hl'))
    have := Rg.at_apart (span_fits hX hs) fg (span_off hX hs (hJ g hg) (.inl (N.tls _ hl' g hg)))
    rwa [Rg.at_zero l] at this

/-! ## The bytes of an accepted file -/

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem of_check {ε α β : Type} {c : Prop} [Decidable c] {e : ε} {f : α → Except ε β} {x : Except ε β} {b : β}
    (h : (if c then throw e >>= f else x) = .ok b) : ¬ c ∧ x = .ok b := by
  split at h
  · cases h
  · next hc => exact ⟨hc, h⟩

private theorem forIn_all {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit.{1})} {P : α → Prop}
    (hf : ∀ x u r, f x u = .ok r → P x ∧ ∃ v, r = .yield v) :
    ∀ (xs : List α) (u v : PUnit.{1}), forIn xs u f = .ok v → ∀ x ∈ xs, P x
  | [], _, _, _ => by simp
  | x :: xs, u, v, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, hx, h⟩ := bind_ok h
    obtain ⟨hp, w, rfl⟩ := hf x u r hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp
    · exact forIn_all hf xs w v h y hy

/-- **An accepted file has each read-only table's bytes at the table's address**, in a `PT_LOAD` segment that is not
writable. That the process has the file's bytes there is a fact of the loader. -/
theorem table_bytes {bs : ByteArray} (hok : verifyX64Elf spec bs lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧ ∀ j (hj : j < spec.rodataSecs.length), ∃ slice,
      elf.isReadOnly (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = true ∧
      elf.vaddrToSlice (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = some slice ∧
      slice.data.toList = spec.rodataSecs[j].2 := by
  have h := verifyX64Elf_bytes hok
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  have h := (of_check (of_check (of_check h).2).2).2
  obtain ⟨_, -, h⟩ := bind_ok h
  have h := (of_check h).2
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  have key := forIn_all (P := fun x ↦ ∃ slice, elf.isReadOnly x.2 x.1.2.length = true ∧
    elf.vaddrToSlice x.2 x.1.2.length = some slice ∧ slice.data.toList = x.1.2) (fun x u r hx ↦ ?_) _ _ _ hc
  · refine ⟨elf, hp, fun j hj ↦ ?_⟩
    have hst := verifyX64Elf_structuralOk hok
    simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
    have hlen := hst.1.1.1.2
    have hjZ : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [hlen, hj]
    have h := key _ (List.getElem_mem hjZ)
    simp only [List.getElem_zip] at h
    rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by simp [List.getD, show j < lay.rodataAddrs.length by omega]]
    exact h
  · obtain ⟨⟨lbl, want⟩, vaddr⟩ := x
    obtain ⟨h1, hx⟩ := of_check hx
    have hx := (of_check hx).2
    split at hx
    · next slice hsl =>
      split at hx
      · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
      · next hne =>
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        exact ⟨⟨slice, by simpa using h1, hsl, hne⟩, _, hx.symm⟩
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

end

#guard_axioms commitLink_not
#guard_axioms commitPre_not
#guard_axioms commitLink_of_layout
#guard_axioms execLink_of_layout
#guard_axioms layoutSecs_of_layout
#guard_axioms objects_of_layout
#guard_axioms table_bytes

end ProverAsm.Runtime.X64
