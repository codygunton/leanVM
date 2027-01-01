module

public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.LibPart
public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.P02CertSrc.StopsHost
import ProverAsm.P02CertSrc.OldGot
import ProverAsm.Runtime.X64.LinkedAppend
import ProverAsm.Runtime.X64.ProverLayout
import ProverAsm.Heavy

/-!
# The linked file has every pinned function, and its read-only objects are in memory

The certificate of the linked test file (`LinkedFileFacts`) speaks of one layout. Its host has the prover's functions and the labels that the file defines. For the C library's functions sections `lib` at the loader's addresses are added (`LibAddrs`).
Here are the premises of the end theorems that the certificate meets on both hosts:

- **`LinkedFileFacts.lists`**: `ListPlaced` and `MorePlaced` on the file's own host; `LinkedFileFacts.layout_lib`, `LinkedFileFacts.lists_lib`: on the host with the library;
- `proverLayoutOk_append`: the one check on the layout `X` gives it for `X ++ Y`; `lib_keys_ne`: no label of the library is the label `l` if no import is;
- `layoutAddr_lib`: a label of the file has the same address in both;
- `LinkedFileFacts.images_at`: where the loader's rule holds (`BytesLoaded`), the objects of both images are in memory. `LinkedFileFacts.pathMask`: so is the constant of the path `/dev/urandom`.

`proverFileOk`, the check that the theorems on a loaded file take, has in addition `verifyX64Elf` with the code of the functions. That check has no rule for the 67 places below.

**What this does not say.** `ListPlaced` speaks of the model's host, not of the bytes that run. At 67 places the linker put one instruction of its own in the place of the pinned pair that calls `__tls_get_addr`, and the host has the pair
(`Deployment.P02.Target.p02`). The host is at load base 0.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs lib : List (FlatSec Instr ConstExpr)} {k top : Nat}

section
variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The one check on the layout stays when sections are appended** whose data follows the checked ones. -/
theorem proverLayoutOk_append {Y : List (FlatSec Instr ConstExpr)}
    (hD : dataSecs spec lay (X ++ Y) = dataSecs spec lay X ++ Y) (h : proverLayoutOk spec lay X = true) :
    proverLayoutOk spec lay (X ++ Y) = true := by
  unfold proverLayoutOk at h ⊢
  obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · unfold proverCodeOk at hc ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    refine Bool.and_eq_true_iff.mpr ⟨h1, List.all_eq_true.mpr fun f hf ↦ ?_⟩
    have := List.all_eq_true.mp h2 f hf
    simp only [Bool.or_eq_true, List.any_append] at this ⊢
    tauto
  · rw [hD]
    exact linkedOk_append hd

end

/-- **`dataSecs` of the checked layout with sections appended.** -/
theorem dataSecs_gap {fs : List FnAt} {ts : List TabAt} {X Y : List (FlatSec Instr ConstExpr)} :
    dataSecs (specOf fs ts) (layOf fs ts) (X ++ Y) = dataSecs (specOf fs ts) (layOf fs ts) X ++ Y := by
  have hr := raw_gap (fs := fs) (ts := ts) (X := X) (Y := Y)
  have hr0 := raw_secs (fs := fs) (ts := ts) (Xs := X)
  have hr' : (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ Y) = (layOf fs ts).rawSectionsExt (specOf fs ts) X ++ Y := by
    rw [hr, hr0]
  unfold dataSecs
  rw [hr']
  exact List.drop_append_of_le_length (by rw [hr0]; simp [specOf])

section
variable {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)}

/-- **No label of the library has the number of `l`**, if no import has. -/
theorem lib_keys_ne (h : LibAddrs imps wk E lib) {l : Label} (hne : ∀ i ∈ imps, labelKey i ≠ labelKey l) :
    (∀ e ∈ labelTab lib, e.1 ≠ labelKey l) ∧ ∀ e ∈ codeTab lib, e.1 ≠ labelKey l := by
  have key : ∀ e ∈ codeTab lib, e.1 ≠ labelKey l := fun e he ↦ by
    obtain ⟨⟨l', hl', hk⟩, -⟩ := codeTab_entry h.own he
    rw [hk]
    exact hne l' (h.known l' (List.mem_flatMap.mpr ⟨_, List.mem_flatMap.mp hl' |>.choose_spec.1, (List.mem_flatMap.mp hl' |>.choose_spec.2)⟩))
  refine ⟨fun e he ↦ ?_, key⟩
  obtain ⟨s, hs, hv⟩ := List.mem_flatMap.mp he
  exact key e (List.mem_flatMap.mpr ⟨s, hs, labelsFrom_sub _ _ _ _ hv⟩)

end

/-- **Each pinned function of the two lists is in the program of the linked file's host.** -/
theorem LinkedFileFacts.lists (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    ListPlaced ∧ MorePlaced :=
  let h := proverLayout_facts hX F.layout.2.1
  ⟨h.1, h.2.1⟩

/-- The one check on the layout stays with the library's sections. -/
theorem LinkedFileFacts.layout_lib (F : LinkedFileFacts bs fs ts Xs k top) : proverLayoutOk (specOf fs ts) (layOf fs ts) (Xs ++ lib) = true :=
  proverLayoutOk_append dataSecs_gap F.layout.2.1

/-- **The same on the host with the C library.** -/
theorem LinkedFileFacts.lists_lib (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    ListPlaced ∧ MorePlaced :=
  let h := proverLayout_facts hX F.layout_lib
  ⟨h.1, h.2.1⟩

/-- **A label of the file keeps its address with the library**, if no import has the name of a label of the file (`hnew`). -/
theorem layoutAddr_lib {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)} (h : LibAddrs imps wk E lib)
    (hnew : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → ∀ i ∈ imps, labelKey i ≠ labelKey l) :
    ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l = some a := fun l a ha ↦
  have hr : (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) = (layOf fs ts).rawSectionsExt (specOf fs ts) Xs ++ lib := by rw [raw_gap, raw_secs]
  have hk := lib_keys_ne h (hnew l a ha)
  layoutAddr_append dataSecs_gap hr ha hk.1 hk.2

/-- **The read-only objects of both images are in memory**, from the certificate and the loader's rule, on each host that has the file's labels at their addresses (`hadr`). -/
theorem LinkedFileFacts.images_at [Kraken.Labels] (F : LinkedFileFacts bs fs ts Xs k top) (hadr : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → (addrOf l).toNat = a) {d : DataMem}
    (hL : BytesLoaded bs d) :
    FileAt proveImageAll d ∧ (∀ r ∈ proveImageAll.readOnly, Mapped d r.1 r.2) ∧ FileAt execOnly d ∧ ∀ r ∈ execOnly.readOnly, Mapped d r.1 r.2 := by
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨hP, hE⟩ := F.images f hf
  have hL := hL f hf
  exact ⟨fileAt_of_check hL hadr hP, mapped_of_check hL hadr hP, fileAt_of_check hL hadr hE, mapped_of_check hL hadr hE⟩

/-- **Each read-only table of the pinned list is in memory**, likewise. -/
theorem LinkedFileFacts.table_at [Kraken.Labels] (F : LinkedFileFacts bs fs ts Xs k top) (hadr : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → (addrOf l).toNat = a) {d : DataMem}
    (hL : BytesLoaded bs d) {t : Kraken.Label × List UInt8} (ht : t ∈ ProverAsm.Statement.X64.proverRodata) : BytesAt d (addrOf t.1) t.2 := by
  obtain ⟨f, hf, -⟩ := F.parse
  have hR : relocsOk f = true := by
    have h := (F.images f hf).1
    simp only [imageOk, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  obtain ⟨a, hW, ha⟩ := F.wholes f hf t (List.mem_append_left _ ht)
  obtain ⟨s, hs, hb⟩ := hW.bytes
  obtain ⟨p, hp, hw, hlo, hhi, hbytes⟩ := has_of_slice hW.readOnly hs hb
  have hw := Bool.and_eq_true_iff.mp hw
  have hlo : p.pVaddr ≤ a := hlo
  have hhi : a + t.2.length ≤ p.pVaddr + p.pFilesz := hhi
  intro i hi
  have e := (hL f hf).readOnly hR p hp (by simpa using hw.1) (by simpa using hw.2) (a - p.pVaddr + i) (by omega) t.2[i]
    (by rw [← Nat.add_assoc]; exact hbytes i _ (List.getElem?_eq_getElem hi))
  rw [show p.pVaddr + (a - p.pVaddr + i) = a + i by omega] at e
  rw [← e, ← hadr _ _ ha, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The constant of the path `/dev/urandom` is in memory.** -/
theorem LinkedFileFacts.pathMask [Kraken.Labels] (F : LinkedFileFacts bs fs ts Xs k top) (hadr : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → (addrOf l).toNat = a) {d : DataMem}
    (hL : BytesLoaded bs d) : Hrk.PathMaskAt d :=
  F.table_at hadr hL (t := (".LCPI1124_0", Hrk.pathMask)) (by decide +kernel)

end

end ProverAsm.P02CertSrc

#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.lists
#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.lists_lib
#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.images_at
#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.table_at
#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.pathMask
