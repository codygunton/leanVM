import ProverAsm.Wave0.Cert.FinPlt
import ProverAsm.Wave0.Cert.Gen.Blocks
import ProverAsm.Wave0.Cert.Raw

/-!
# The label table of the image (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 roLit gotLit relLit daLit dtLit pltLit
  codeLit runLit code0 sizes0 rodata0 got0 relro0 data0 dtpoff0 P.scanRipJmpsAux P.decodeX64Instr

/-! ## The label table -/

def fst2 (t : Nat × Nat × Nat) : Nat × Nat := (t.1, t.2.1)

/-- The labels after the code's: the tables, the slots, the statics, the windows, the stub. -/
def restOf (ro rel da : List (Nat × Nat × Nat)) (got dt pl : List (Nat × Nat)) : List (Nat × Nat) :=
  ro.map fst2 ++ (got ++ (rel.map fst2 ++ (da.map fst2 ++ (dt ++ pl))))

theorem keys_of {spec : X64ElfSpec} {lay : X64ElfLayout} {plt : List (Label × Nat)} {ro rel da : List (Nat × Nat × Nat)}
    {got dt pl : List (Nat × Nat)}
    (h1 : (spec.rodataSecs.zip lay.rodataAddrs).map (fun x => (labelKey x.1.1, x.2, x.1.2.length)) = ro)
    (h2 : (spec.relroSecs.zip lay.relroAddrs).map (fun x => (labelKey x.1.1, x.2, sizeOf x.1.2)) = rel)
    (h3 : (spec.dataSecs.zip lay.dataAddrs).map (fun x => (labelKey x.1.1, x.2, sizeOf x.1.2)) = da)
    (h4 : lay.gotAddrs.map (fun x => (labelKey (gotLabel x.1), x.2)) = got) (h5 : lay.dtpoffAddrs.map byKey = dt)
    (h6 : plt.map byKey = pl) : (lay.labelTable spec ++ plt).map byKey =
      ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).flatMap labelsOf ++ restOf ro rel da got dt pl := by
  subst h1 h2 h3 h4 h5 h6
  unfold X64ElfLayout.labelTable restOf
  simp only [List.map_append, List.append_assoc, List.map_flatMap, List.map_map]
  rfl

theorem len_split {T : KTree} {i j : Nat} {ls : List (Nat × Nat)} (h : tableLen T i j ls = true) :
    tableK T i ls = true ∧ i + ls.length = j :=
  ⟨(Bool.and_eq_true_iff.mp h).1, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2⟩

theorem table_of {spec : X64ElfSpec} {elf : File} {n B i m d : Nat} {T : KTree} {xt : Label → Option Nat} {xs : List FnX}
    {tb : List (Label × Nat)} {rest : List (Nat × Nat)} (hb : Block spec elf n B T xt xs 0 i d)
    (hk : tb.map byKey = xs.flatMap labelsOf ++ rest) (hr : tableLen T i m rest = true) (hc : Nat.beq T.count m = true) :
    tableOk T 0 tb = true ∧ countOk T tb = true := by
  obtain ⟨h1, h2⟩ := len_split hr
  constructor
  · rw [tableK_eq, hk]
    exact tableK_append hb.table (by rw [hb.len]; exact h1)
  · have h3 := congrArg List.length hk
    rw [List.length_map, List.length_append] at h3
    have h4 := hb.len
    unfold countOk
    rw [Nat.eq_of_beq_eq_true hc, h3, show (xs.flatMap labelsOf).length + rest.length = m by omega]
    exact Nat.beq_refl m

noncomputable def restK : List (Nat × Nat) := restOf roLit relLit daLit gotLit dtLit pltLit

#kernel_true rest_ok : tableLen labels0 23035 24005 restK
#kernel_true got_keys : pairsEq (lay0.gotAddrs.map fun x => (labelKey (gotLabel x.1), x.2)) gotLit
#kernel_true win_keys : pairsEq (lay0.dtpoffAddrs.map byKey) dtLit
#kernel_true plt_keys : pairsEq (plt0.map byKey) pltLit
#kernel_true lab_count : Nat.beq labels0.count 24005

/-- The checker's label table: the layout's, then the stub's. -/
noncomputable def table0 : List (Label × Nat) := lay0.labelTable pinnedSpec ++ plt0

attribute [local irreducible] lay0 plt0

theorem table_keys : table0.map byKey =
    ((pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes).flatMap labelsOf ++ restK := by
  unfold table0 restK
  exact keys_of ro_lit rel_lit da_lit (pairsEq_eq got_keys) (pairsEq_eq win_keys) (pairsEq_eq plt_keys)

theorem blk0 : ∃ d, d ≤ 540000 ∧ Block pinnedSpec elf0 imgSize B0 labels0 xt0
    ((pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes) 0 23035 d := by
  obtain ⟨d, hd, h⟩ := blk_all
  exact ⟨d, Nat.le_of_ble_eq_true hd, h⟩

theorem table_both : tableOk labels0 0 table0 = true ∧ countOk labels0 table0 = true := by
  obtain ⟨d, -, h⟩ := blk0
  exact table_of h table_keys rest_ok lab_count

theorem table_ok : tableOk labels0 0 table0 = true := table_both.1

theorem lookup0 : (fun l => (table0.find? (fun p => p.1 == l)).map (·.2)) = lkT labels0 :=
  funext fun l => lookup_eq table_both.1 table_both.2 l

#print axioms lookup0

end

end Wave0.Cert
