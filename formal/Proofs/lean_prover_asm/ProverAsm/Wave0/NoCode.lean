module

public import ProverAsm.Wave0.StopsApart
public import Bridge.ProverAsm.StatementX64.Prove
import Elf.X64.Sym.Lemmas
import all Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.ElfWitness

/-!
# The end statements are vacuous on a linked host with no code for the C library

The extension sections `X` of a real process hold the loader's bindings as labels. The checker decodes no code of the C
library, and `LinkedRuntimeInstance` asks for none. But `EntryPre` takes `Contracts`, which says that a machine started at
`memcpy` returns. If no section with bytes starts at `memcpy`'s address (`noCodeAt`), the machine there meets the filler
between two sections and stops. So `MemcpySpec` is false for every stack budget that some state meets
(`memcpySpec_false`), and no state meets `EntryPre` (`no_entryPre`): `ProveCorrectOn` and `ExecuteCorrectOn` hold there
with nothing said.
-/

namespace Wave0.Instance

open NativeRustc NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Runtime

@[expose] public section

/-- `l` starts a section, no section with bytes starts there, and a section starts later. -/
def noCodeAt (secs : List (FlatSec Instr ConstExpr)) (l : Label) : Bool :=
  (headAddr secs l).any fun v => secs.all (fun s => s.vaddr != v || s.byteLen == 0) && secs.any fun s => decide (v < s.vaddr)

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem step1_word [Host] {f : Nat} {n : Nat} {c : ConstExpr} (hd : Host.prog[f]? = some (.word n c))
    (hn : n ≠ 0) (hs : 0 < Host.layout.size f) (d : MachineData) (post : MachineState → Prop) :
    ¬ step1 Host.exe ⟨d, Host.addrOf f⟩ post := by
  intro h
  unfold step1 Executable.step at h
  dsimp only at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hs)] at h
  obtain ⟨k, hk⟩ : ∃ k, Host.layout.size f = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hs).symm⟩
  simp only [Directives.interp, Directive.interp, hk] at h
  rw [ite_eq_right (by simpa using hn)] at h
  exact h

/-- **No step from an address where only labels are**, if a section starts later. -/
theorem no_step (hX : lay.structuralOkExt spec X = true) {m : Nat} (hm : m < (lay.sortedSectionsExt spec X).length)
    (h0 : ∀ i (hi : i < (lay.sortedSectionsExt spec X).length),
      (lay.sortedSectionsExt spec X)[i].vaddr = (lay.sortedSectionsExt spec X)[m].vaddr →
        (lay.sortedSectionsExt spec X)[i].byteLen = 0)
    {z : Nat} (hz : z < (lay.sortedSectionsExt spec X).length)
    (hlt : (lay.sortedSectionsExt spec X)[m].vaddr < (lay.sortedSectionsExt spec X)[z].vaddr) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ (d : MachineData) (post : MachineState → Prop),
      ¬ step1 Host.exe ⟨d, Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m)⟩ post := by
  let _ : Host := mkX64HostExt spec lay X hX
  -- the last section at that address
  have key : ∀ n g, z - g = n → ∀ hg : g < (lay.sortedSectionsExt spec X).length,
      (lay.sortedSectionsExt spec X)[g].vaddr = (lay.sortedSectionsExt spec X)[m].vaddr →
      ∃ g', ∃ hg' : g' + 1 < (lay.sortedSectionsExt spec X).length,
        (lay.sortedSectionsExt spec X)[g'].vaddr = (lay.sortedSectionsExt spec X)[m].vaddr ∧
          (lay.sortedSectionsExt spec X)[m].vaddr < (lay.sortedSectionsExt spec X)[g' + 1].vaddr := by
    intro n
    induction n with
    | zero =>
      intro g hn hg hv
      exfalso
      have hgz : z ≤ g := by omega
      rcases Nat.lt_or_eq_of_le hgz with h | h
      · have := (sortedSec hX hz).2.2.2 g hg h
        omega
      · subst h
        omega
    | succ n ih =>
      intro g hn hg hv
      have hg1 : g + 1 < (lay.sortedSectionsExt spec X).length := by omega
      by_cases h : (lay.sortedSectionsExt spec X)[g + 1].vaddr = (lay.sortedSectionsExt spec X)[m].vaddr
      · exact ih (g + 1) (by omega) hg1 h
      · refine ⟨g, hg1, hv, ?_⟩
        have := (sortedSec hX hg).2.2.2 (g + 1) hg1 (by omega)
        omega
  obtain ⟨g, hg1, hv, hv'⟩ := key _ m rfl hm rfl
  have hlen := h0 g (by omega) hv
  have hgap := flat_gap (lay.sortedSectionsExt spec X) g hg1
  have hgap : Host.prog[flatOffsetOf (lay.sortedSectionsExt spec X) g +
      ((lay.sortedSectionsExt spec X)[g]'(by omega)).prog.length]? = _ := hgap
  have hsz : Host.layout.size (flatOffsetOf (lay.sortedSectionsExt spec X) g +
      ((lay.sortedSectionsExt spec X)[g]'(by omega)).prog.length) =
      (lay.sortedSectionsExt spec X)[g + 1].vaddr - (lay.sortedSectionsExt spec X)[m].vaddr := by
    refine (Sizes.toLayout_size (lay.flatLayoutExt spec X) _ hgap).trans ?_
    show _ - (_ + _) = _
    rw [hlen, hv]
    rfl
  obtain ⟨-, a1, b1, -⟩ := sortedSec hX hg1
  have am := (sortedSec hX hm).2.1
  have hs := Host.addrOf_succ hgap
  rw [← flatOffset_succ _ g hg1, a1, hsz] at hs
  have ha : Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) =
      Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) g +
        ((lay.sortedSectionsExt spec X)[g]'(by omega)).prog.length) := by
    rw [am]
    apply Int64.toBitVec_inj.mp
    have hs := congrArg Int64.toBitVec hs
    rw [Int64.toBitVec_add] at hs
    generalize (Host.addrOf _).toBitVec = x at hs ⊢
    generalize (lay.sortedSectionsExt spec X)[g + 1].vaddr = v' at hs hv' b1
    generalize (lay.sortedSectionsExt spec X)[m].vaddr = v at hs hv' ⊢
    have hs : BitVec.ofNat 64 v' = x + BitVec.ofNat 64 (v' - v) := hs
    show BitVec.ofNat 64 v = x
    have e : BitVec.ofNat 64 v' = BitVec.ofNat 64 v + BitVec.ofNat 64 (v' - v) := by
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    rw [e] at hs
    have hs := congrArg (· - BitVec.ofNat 64 (v' - v)) hs
    simpa only [BitVec.add_sub_cancel] using hs
  intro d post
  rw [ha]
  exact step1_word hgap (by omega) (by omega) d post

/-- **A contract at an address with no code holds of no state**: the machine there neither returns nor steps. -/
theorem spec_empty (hX : lay.structuralOkExt spec X = true) {l : _root_.Label}
    (hc : noCodeAt (lay.rawSectionsExt spec X) l = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {P Q}, Spec (Kraken.label! l) P Q → ∀ m, ¬ P m := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro P Q h m hP
  unfold noCodeAt at hc
  match hv : headAddr (lay.rawSectionsExt spec X) l with
  | none =>
    rw [hv] at hc
    cases hc
  | some v =>
  rw [hv] at hc
  simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨h0, s', hs', hlt⟩ := hc
  obtain ⟨s, hs, hh, rfl⟩ := sec_of_headAddr hv
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs)
  obtain ⟨z, hz, e'⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs')
  have hi : i < (lay.sortedSectionsExt spec X).length := hi
  have hz : z < (lay.sortedSectionsExt spec X).length := hz
  have e : (lay.sortedSectionsExt spec X)[i] = s := e
  have e' : (lay.sortedSectionsExt spec X)[z] = s' := e'
  obtain ⟨rest, ep⟩ := headOf_eq hh
  have hl : Kraken.label! l = Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) i) := by
    have h := (sortedSec hX hi).1.label (j := 0) (l := l) (by rw [e, ep]; rfl)
    rwa [Nat.add_zero] at h
  have hstuck := no_step hX hi (fun j hj hv => (h0 _ ((mem_sortByVaddr _ _).mp (List.getElem_mem hj))).resolve_left
    (by rw [hv, e]; simp)) hz (by rw [e, e']; exact hlt)
  have hrun := h m hP
  rw [hl] at hrun
  cases hrun with
  | done _ h =>
    have h := h.2.1
    revert h
    show rspOf m = rspOf m + 8#64 → False
    generalize rspOf m = x
    intro h
    bv_omega
  | step _ mid h _ => exact hstuck _ _ h

/-- **`memcpy`'s contract is false where no code starts at `memcpy`**, for each stack budget that a state meets. -/
theorem memcpySpec_false (hX : lay.structuralOkExt spec X = true)
    (hc : noCodeAt (lay.rawSectionsExt spec X) "memcpy" = true) {S : Nat} {m : MachineData} (hst : StackOk m S) :
    letI : Host := mkX64HostExt spec lay X hX
    ¬ MemcpySpec S := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro h
  let m' : MachineData := { m with regs := (m.regs.set64 .rdx 0).set64 .rdi 0, df := false }
  have hr : rspOf m' = rspOf m := by
    show ((m.regs.set64 .rdx 0).set64 .rdi 0).get64 .rsp = m.regs.get64 .rsp
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_ne _ _ (by decide)]
  have hd : (reg m' .rdi).toNat = 0 := by
    show (((m.regs.set64 .rdx 0).set64 .rdi 0).get64 .rdi).toNat = 0
    rw [Sym.get64_set64_self]
    rfl
  have hn : (reg m' .rdx).toNat = 0 := by
    show (((m.regs.set64 .rdx 0).set64 .rdi 0).get64 .rdx).toNat = 0
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_self]
    rfl
  have hk : ∀ n, StackOk m n → StackOk m' n := fun n hn => by
    unfold StackOk at hn ⊢
    rw [hr]
    exact hn
  have hs0 : StackOk m 0 := by
    obtain ⟨h1, h2, h3⟩ := hst
    refine ⟨Nat.zero_le _, h2, fun i hi => ?_⟩
    have h := h3 (S + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h
    simpa using h
  have hpre : MemcpyPre m' := by
    unfold MemcpyPre
    dsimp only
    rw [hn]
    refine ⟨hk 0 hs0, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), ?_, ?_, ?_, ?_⟩
    · unfold NoWrap; omega
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Apart; omega
  exact spec_empty hX hc h m' ⟨hpre, hk S hst, rfl⟩

/-- **`__tls_get_addr`'s contract there leaves no state that calls it**: with it, no state meets the runtime's
precondition and has a `tls_index` at RDI. -/
theorem tlsGetAddr_empty (hX : lay.structuralOkExt spec X = true)
    (hc : noCodeAt (lay.rawSectionsExt spec X) "__tls_get_addr" = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {rt S tb}, TlsGetAddrSpec rt S tb → ∀ σ m, RtPre rt S σ m → Mapped m.dmem (reg m .rdi) 16 →
      NoWrap (reg m .rdi) 16 → m.df = false → False := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro rt S tb h σ m h1 h2 h3 h4
  exact spec_empty hX hc (h σ) m ⟨h1, h2, h3, h4⟩

/-- **No state meets `EntryPre`** on a linked host with no code at `memcpy`, at any parameters. -/
theorem no_entryPre (hX : lay.structuralOkExt spec X = true)
    (hc : noCodeAt (lay.rawSectionsExt spec X) "memcpy" = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {S Sw frames unit rt tb cell off Img x R own buf cap m ret},
      ¬ EntryPre S Sw (S + frames) unit rt tb cell off Img x R own buf cap m ret := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro S Sw frames unit rt tb cell off Img x R own buf cap m ret h
  unfold EntryPre at h
  obtain ⟨-, -, -, -, -, -, ⟨hC, σ, hP, -⟩, -⟩ := h
  exact memcpySpec_false hX hc hP.1 hC.1.1

/-- **So the end statements say nothing there.** -/
theorem endStatements_vacuous (hX : lay.structuralOkExt spec X = true)
    (hc : noCodeAt (lay.rawSectionsExt spec X) "memcpy" = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ S Sw frames, ProveCorrectOn S Sw (S + frames) ∧ ExecuteCorrectOn S Sw (S + frames) := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro S Sw frames
  constructor
  · unfold ProveCorrectOn
    intros
    exact absurd (by assumption) (no_entryPre hX hc)
  · unfold ExecuteCorrectOn
    intros
    exact absurd (by assumption) (no_entryPre hX hc)

end

end Wave0.Instance
