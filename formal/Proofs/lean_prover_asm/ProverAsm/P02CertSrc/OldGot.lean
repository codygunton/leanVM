module

public import ProverAsm.P02CertSrc.OldSpec
public import ProverAsm.P02CertSrc.OldNames
public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.SitesFast
public import ProverAsm.Runtime.X64.KeyName
import ProverAsm.Runtime.X64.Decoder.Parse
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# The import slots of the old specification, from the certificate

`layOld fs ts Xs order`: the layout of the old checker, with all its fields, from the certificate's lists: each object at the certificate's address of its label. `order` is the order of the 34 import slots: the
old checker's search lists them as it meets them in the code.

`got_of_facts`: **the clause `x64GotEvidenceOk` of the frozen `P02` follows from `LinkedFileFacts`**, for each order of the slots.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.X64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- The certificate's address of a label. -/
def certAddr (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (l : Label) : Nat := (layoutAddr (specOf fs ts) (layOf fs ts) Xs l).getD 0

/-- **The old checker's layout of the certificate**: the functions with their addresses and sizes, and each table, import slot, relocated table, static and thread-local of the old specification at the
certificate's address of its label. -/
def layOld (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (order : List Label) : OldElf.X64ElfLayout where
  codeAddrs := fs.map (·.2.1)
  instrSizes := fs.map (·.2.2)
  rodataAddrs := OldElf.proverX64ElfSpec.rodataSecs.map fun t ↦ certAddr fs ts Xs t.1
  gotAddrs := order.map fun s ↦ (s, certAddr fs ts Xs (gotLabel s))
  relroAddrs := OldElf.proverX64ElfSpec.relroSecs.map fun t ↦ certAddr fs ts Xs t.1
  dataAddrs := OldElf.proverX64ElfSpec.dataSecs.map fun t ↦ certAddr fs ts Xs t.1
  dtpoffAddrs := OldElf.proverX64ElfSpec.tlsSyms.map fun s ↦ (OldElf.x64DtpoffLabel s, certAddr fs ts Xs (OldElf.x64DtpoffLabel s))
  rodataFold := true

end

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat} {f : File}

/-- The fields of the layout, to rewrite with. -/
theorem layOld_rodata {order : List Label} : (layOld fs ts Xs order).rodataAddrs = OldElf.proverX64ElfSpec.rodataSecs.map fun t ↦ certAddr fs ts Xs t.1 := by rw [layOld]
theorem layOld_relro {order : List Label} : (layOld fs ts Xs order).relroAddrs = OldElf.proverX64ElfSpec.relroSecs.map fun t ↦ certAddr fs ts Xs t.1 := by rw [layOld]
theorem layOld_data {order : List Label} : (layOld fs ts Xs order).dataAddrs = OldElf.proverX64ElfSpec.dataSecs.map fun t ↦ certAddr fs ts Xs t.1 := by rw [layOld]

theorem append_beq (a b s : String) : (a ++ s == b ++ s) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact String.toList_inj.mp (List.append_cancel_right this)

/-- **The certificate's import slot is the old checker's.** -/
theorem loaderSlot_of_import (hN : ∀ s ∈ f.dynsym, Named s) {sfx x : String} (hx : x ≠ "") {a : Nat} (h : ImportSlot f sfx (x ++ sfx) a) :
    f.loaderSlotCheck x = .ok a := by
  obtain ⟨r, s, h1, h2, h3, h4, rfl, h6, h7, h8, h9, h10, h11⟩ := h
  have hs : s.name = x := by
    have := append_beq x s.name sfx
    rw [← h3, beq_self_eq_true] at this
    exact (beq_iff_eq.mp this.symm).symm
  have e : (fun r : Rela ↦ (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      f.dynsym[r.symIdx.toNat]?.any (·.nameBytes == x.toUTF8.data.toList)) = fun r ↦ (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
        f.dynsym[r.symIdx.toNat]?.any fun s ↦ s.name ++ sfx == x ++ sfx := by
    funext r
    congr 1
    cases e : f.dynsym[r.symIdx.toNat]? with
    | none => rfl
    | some t =>
      show (t.nameBytes == _) = (t.name ++ sfx == x ++ sfx)
      rw [named_beq (hN t (List.mem_of_getElem? e)) hx, append_beq]
  obtain ⟨w1, w2⟩ := Bool.or_eq_false_iff.mp h11
  unfold File.loaderSlotCheck
  dsimp only
  rw [e, h1]
  simp only [h2, h4, h6, h7, h8, h9, h10, w1, Option.any_some, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false, bind, Except.bind, pure, Except.pure]

/-- **Each label of the certificate's layout has its binding in the file.** -/
theorem LinkedFileFacts.bound (F : LinkedFileFacts bs fs ts Xs k top) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {l : Label}
    (hl : l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs)) :
    ∃ a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a ∧ certAddr fs ts Xs l = a ∧ NameBinding f l a := by
  have h := F.names f hf
  unfold namesOk at h
  simp only [Bool.and_eq_true] at h
  have h := List.all_eq_true.mp h.1.1.1.1 l hl
  unfold certAddr
  cases e : layoutAddr (specOf fs ts) (layOf fs ts) Xs l with
  | none => rw [e] at h; cases h
  | some a =>
    rw [e] at h
    exact ⟨a, rfl, rfl, nameBinding_of_at h⟩

/-- A region with a section of its own begins with a label of the layout. -/
theorem LinkedFileFacts.own (F : LinkedFileFacts bs fs ts Xs k top) {l : Label} {o n : Nat} (h : (l, o, n) ∈ ownRg proveImageAll) :
    l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) := by
  have hl := F.linked
  unfold linkedOk at hl
  simp only [Bool.and_eq_true] at hl
  have hs := List.all_eq_true.mp hl.1.1.1.1.1.1.1.1.1.1.1.2 _ h
  obtain ⟨e, he, h2⟩ := List.any_eq_true.mp hs
  obtain ⟨s, hm, hk⟩ := List.mem_filterMap.mp he
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
  have h1 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h2).1
  unfold headKey at hc
  split at hc
  · next l' rest hp =>
    obtain rfl : l = l' := labelKey_eq' (h1.trans (Option.some.inj hc).symm)
    refine List.mem_flatMap.mpr ⟨s, dataSecs_sub hm, ?_⟩
    rw [hp]
    exact List.mem_cons_self
  · cases hc

/-- A label in an operand of a pinned function is a label of the layout. -/
theorem LinkedFileFacts.operand (F : LinkedFileFacts bs fs ts Xs k top) {g : FnAt} (hg : g ∈ fs) {i : Instr} (hi : .instr i ∈ g.1.2) {l : Label} (hl : l ∈ instrLabels i) :
    l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) := by
  obtain ⟨f, hf, -⟩ := F.parse
  have h := F.names f hf
  unfold namesOk at h
  simp only [Bool.and_eq_true] at h
  have hs : fnSec g ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) Xs := by
    rw [raw_eq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.2 _ hs) (.instr i) hi) l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨⟨s, hs, j, hj, -⟩, -⟩ := layoutAddr_at ha
  exact List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩⟩

/-- The sections of the layout. -/
theorem raw_secs : (layOf fs ts).rawSectionsExt (specOf fs ts) Xs = fs.map fnSec ++ (ts.map tabSec ++ Xs) := raw_eq

/-- A label that an operand of a pinned function names, found by its number. -/
theorem LinkedFileFacts.code_label (F : LinkedFileFacts bs fs ts Xs k top) {e : Label} {c : _root_.Program} (hm : (e, c) ∈ proverFunctions ++ proverFunctionsMore) {l : Label}
    (h : (c.any fun | .instr i => (instrLabels i).any fun l' ↦ Nat.beq (labelKey l') (labelKey l) | _ => false) = true) :
    l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) := by
  rw [← F.functions] at hm
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
  obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp h
  cases d with
  | instr i =>
    obtain ⟨l', hl, hk⟩ := List.any_eq_true.mp hi
    rw [← labelKey_eq' (Nat.eq_of_beq_eq_true hk)]
    exact F.operand hg (by rw [e]; exact hd) hl
  | _ => cases hi

theorem LinkedFileFacts.write_label (F : LinkedFileFacts bs fs ts Xs k top) : "write@GOTPCREL" ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) :=
  F.code_label (List.mem_append_right _ (List.mem_of_getElem? (i := 8) (a := (ProverX64V3Clmul.Runtime.StderrWriteAll.entryLabel, ProverX64V3Clmul.Runtime.StderrWriteAll.code)) rfl)) (by decide +kernel)

theorem LinkedFileFacts.getpid_label (F : LinkedFileFacts bs fs ts Xs k top) : "getpid@GOTPCREL" ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) :=
  F.code_label (List.mem_append_left _ (List.mem_of_getElem? (i := 108) (a := (ProverX64V3Clmul.Execute.ExecuteExecuteOnce.entryLabel, ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code)) rfl))
    (by decide +kernel)

/-- The import slots of the old specification, but those of `write` and `getpid`, are objects of the certificate's image. -/
theorem got_own : (OldElf.proverGotSyms.map fun s ↦ labelKey (gotLabel s)).all (fun k ↦ Nat.beq k (labelKey "write@GOTPCREL") || Nat.beq k (labelKey "getpid@GOTPCREL") ||
    (ownRg proveImageAll).any fun r ↦ Nat.beq (labelKey r.1) k && Nat.beq r.2.1 0) = true := by
  decide +kernel

theorem got_named : (OldElf.proverGotSyms.map fun s ↦ labelKey (gotLabel s)).all (fun k ↦ noEnd sTls k && noEnd sIdx k) = true ∧ OldElf.proverGotSyms.all (fun s ↦ !Nat.beq (labelKey s) 0) = true := by
  decide +kernel

/-- **The layout has each import slot of the old specification.** -/
theorem LinkedFileFacts.got_label (F : LinkedFileFacts bs fs ts Xs k top) {s : Label} (hs : s ∈ OldElf.proverGotSyms) :
    gotLabel s ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp got_own _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [labelKey_eq' (Nat.eq_of_beq_eq_true h)]
      exact F.write_label
    · rw [labelKey_eq' (Nat.eq_of_beq_eq_true h)]
      exact F.getpid_label
  · obtain ⟨⟨l, o, n⟩, hr, h⟩ := List.any_eq_true.mp h
    rw [← labelKey_eq' (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).1)]
    exact F.own hr

/-- **Each import slot of the old layout is the one that the loader fills.** -/
theorem slot_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {s : Label} (hs : s ∈ OldElf.proverGotSyms) :
    f.loaderSlotCheck s = .ok (certAddr fs ts Xs (gotLabel s)) := by
  have n0 := List.all_eq_true.mp got_named.1 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have n2 : isTls (gotLabel s) = false := noEnd_sound (Bool.and_eq_true_iff.mp n0).1 rfl sTls_key
  have n3 : (gotLabel s).endsWith "@TLSLD" = false := noEnd_sound (Bool.and_eq_true_iff.mp n0).2 rfl sIdx_key
  have n4 : (gotLabel s).endsWith "@GOTPCREL" = true := endsWith_iff.mpr ⟨s, rfl⟩
  have n1 : s ≠ "" := fun e ↦ by
    have := List.all_eq_true.mp got_named.2 s hs
    rw [e, show Nat.beq (labelKey "") 0 = true by decide +kernel] at this
    cases this
  obtain ⟨a, -, ha, hb⟩ := F.bound hf (F.got_label hs)
  unfold NameBinding at hb
  rw [n2, n3, n4] at hb
  simp only [Bool.false_eq_true, ite_false, ite_true] at hb
  rw [ha]
  exact loaderSlot_of_import (parse_named hf).2 n1 hb.2

theorem lookup_map {g : Label → Nat} : ∀ {l : List Label} {s : Label}, s ∈ l → ((l.map fun s ↦ (s, g s)).find? fun p ↦ p.1 == s).map (·.2) = some (g s)
  | t :: l, s, h => by
    rw [List.map_cons, List.find?_cons]
    cases e : t == s with
    | true => rw [beq_iff_eq.mp e]; rfl
    | false =>
      refine lookup_map ((List.mem_cons.mp h).resolve_left fun c ↦ ?_)
      rw [c, beq_self_eq_true] at e
      cases e

/-- **The clause on the import slots.** -/
theorem got_of_facts (F : LinkedFileFacts bs fs ts Xs k top) {order : List Label} (ho : order.Perm OldElf.proverGotSyms) :
    OldElf.x64GotEvidenceOk OldElf.proverX64ElfSpec bs (layOld fs ts Xs order) = true := by
  obtain ⟨f, hf, -⟩ := F.parse
  have key : OldElf.x64GotEvidenceCheck OldElf.proverX64ElfSpec f (layOld fs ts Xs order) = .ok () := by
    unfold OldElf.x64GotEvidenceCheck
    have h0 : OldElf.proverX64ElfSpec.extGotSyms.isEmpty = false := rfl
    rw [h0]
    simp only [Bool.false_eq_true, ite_false, bind, Except.bind]
    rw [ParseFast.forIn_ok]
    · dsimp only
      rw [ParseFast.forIn_ok]
      · rfl
      intro s hs
      have e : (layOld fs ts Xs order).lookupGot s = some (certAddr fs ts Xs (gotLabel s)) := lookup_map (g := fun s ↦ certAddr fs ts Xs (gotLabel s)) (ho.mem_iff.mpr hs)
      simp only [e, slot_of_facts F hf hs, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rfl
    · intro p hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      have e : OldElf.proverX64ElfSpec.extGotSyms.contains s = true := List.contains_iff_mem.mpr (ho.mem_iff.mp hs)
      simp only [e, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rfl
  unfold OldElf.x64GotEvidenceOk
  rw [hf]
  show (match OldElf.x64GotEvidenceCheck OldElf.proverX64ElfSpec f (layOld fs ts Xs order) with | .ok () => true | .error _ => false) = true
  rw [key]

end

#guard_axioms got_of_facts

end ProverAsm.P02CertSrc
