module

public import Elf.X64.Linear
public import Elf.X64.Frame

/-!
# Kernel-checked placement of a function of thousands of directives

`bigProg`, 200 labels each before 40 instructions of 2 bytes (8200 directives), is placed at
`0x10000` and a table at `0x20000`. The kernel decides `structuralOk` through
`structuralOk_of_linear`, and `X64ElfLayout.structuralOk_addrOf` with `Placed.label` gives the
address of the label `L150`. `big_noZmmsDf` checks every directive of the host's program with
`noZmmsDf` through `mkX64Host_prog_all`, evaluating only the code function.
-/

namespace NativeRustcX64.LinearTest

open NativeRustcX64 NativeRustcX64.BinaryBridge

/-- The labels, literal: the kernel does not evaluate a computed string. -/
private def bigLabels : List Label :=
  ["L0", "L1", "L2", "L3", "L4", "L5", "L6", "L7", "L8", "L9", "L10", "L11", "L12", "L13", "L14",
    "L15", "L16", "L17", "L18", "L19", "L20", "L21", "L22", "L23", "L24", "L25", "L26", "L27",
    "L28", "L29", "L30", "L31", "L32", "L33", "L34", "L35", "L36", "L37", "L38", "L39", "L40",
    "L41", "L42", "L43", "L44", "L45", "L46", "L47", "L48", "L49", "L50", "L51", "L52", "L53",
    "L54", "L55", "L56", "L57", "L58", "L59", "L60", "L61", "L62", "L63", "L64", "L65", "L66",
    "L67", "L68", "L69", "L70", "L71", "L72", "L73", "L74", "L75", "L76", "L77", "L78", "L79",
    "L80", "L81", "L82", "L83", "L84", "L85", "L86", "L87", "L88", "L89", "L90", "L91", "L92",
    "L93", "L94", "L95", "L96", "L97", "L98", "L99", "L100", "L101", "L102", "L103", "L104", "L105",
    "L106", "L107", "L108", "L109", "L110", "L111", "L112", "L113", "L114", "L115", "L116", "L117",
    "L118", "L119", "L120", "L121", "L122", "L123", "L124", "L125", "L126", "L127", "L128", "L129",
    "L130", "L131", "L132", "L133", "L134", "L135", "L136", "L137", "L138", "L139", "L140", "L141",
    "L142", "L143", "L144", "L145", "L146", "L147", "L148", "L149", "L150", "L151", "L152", "L153",
    "L154", "L155", "L156", "L157", "L158", "L159", "L160", "L161", "L162", "L163", "L164", "L165",
    "L166", "L167", "L168", "L169", "L170", "L171", "L172", "L173", "L174", "L175", "L176", "L177",
    "L178", "L179", "L180", "L181", "L182", "L183", "L184", "L185", "L186", "L187", "L188", "L189",
    "L190", "L191", "L192", "L193", "L194", "L195", "L196", "L197", "L198", "L199"]

private def bigProg : Program :=
  bigLabels.flatMap fun l => .label l :: List.replicate 40 (.instr (.regular .W64 .W64 .ret))

private def bigSpec : X64ElfSpec where
  codeFns := [("big", bigProg)]
  rodataSecs := [("ro", [1, 2, 3, 4])]
  gotSyms := []
  hiddenSyms := []

private def bigLay : X64ElfLayout where
  codeAddrs := [0x10000]
  instrSizes := [List.replicate 8000 2]
  rodataAddrs := [0x20000]
  gotAddrs := []

private theorem bigLay_structuralOk : bigLay.structuralOk bigSpec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- `L150`, directive `150 · 41`, is at `0x10000 + 150 · 80`. -/
theorem big_label :
    letI : Host := mkX64Host bigSpec bigLay bigLay_structuralOk
    Kraken.label! "L150" = Int64.ofNat 0x12EE0 := by
  letI : Host := mkX64Host bigSpec bigLay bigLay_structuralOk
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf bigSpec bigLay bigLay_structuralOk (i := 0) (by decide)
  have hl : bigSpec.codeFns[0].2[6150]? = some (.label "L150") := by decide +kernel
  have hj : 6150 ≤ bigSpec.codeFns[0].2.length := by decide +kernel
  have hoff : bigLay.codeAddrs.getD 0 0 + codeOffset bigSpec.codeFns[0].2 (bigLay.instrSizes.getD 0 []) 6150 =
      0x12EE0 := by decide +kernel
  exact (Placed.label hP hl).trans ((hA 6150 hj).trans (congrArg Int64.ofNat hoff))

/-- No directive of the host's program writes `zmms` or `df`. -/
theorem big_noZmmsDf : (mkX64Host bigSpec bigLay bigLay_structuralOk).prog.all noZmmsDf = true :=
  mkX64Host_prog_all bigSpec bigLay bigLay_structuralOk noZmmsDf (by decide +kernel) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)

end NativeRustcX64.LinearTest
