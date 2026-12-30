module

public import ProverX64V3Clmul.Shim.StartK.PNewPre
public import ProverX64V3Clmul.Shim.StartK.Leaves
import ProverX64V3Clmul.Shim.ProgramNew.Kit
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.Cuts

/-!
# `start`'s phase H: `Program::new` and the return

From `h669` (`.LBB19_133`, before `Program::new`): the compiled program built in the frame
(`480(%rsp)`), `Program::new` called on it, its program copied into the slot and returned, or its
failure (`BAD_PROGRAM`) after the witness's drop. `tailWalk` proves `TailWalk` for a call
that meets `SHyp`. `Program::new` stops only at a failed allocation (`AllocStop`), which `Final` admits
(`allocAbort_of_stop`).

The premises of `tailWalk`: `SHyp` (the entry), `start`'s code placed, and the callees' contracts
(`StartCalleesCore`), of which it reads `programNew`, `witnessVecDrop` and those of `tailWalk_of`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Model.Shim (Leads start fail programNew)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.Commit.X64 (OffStack RegionsApart)
open ProverAsm.Statement.TranscriptTier (InRegions)

set_option linter.unusedSectionVars false

set_option Elab.async false

@[expose] public section

/-! ## The stop of `Program::new` -/

/-- **A failed allocation's stop is `AllocAbort`**: `handle_alloc_error`, or `raw_vec::handle_error` with RDI not `0`, so with no capacity overflow. -/
theorem allocAbort_of_stop [Kraken.Labels] {st : MachineState} (h : AllocStop st) : ProverX64V3Clmul.Runtime.AllocAbort st :=
  h.elim .of_alloc fun h ↦ .of_raw h.1 h.2

/-! ## The walks past the checks -/

sym_walk wH669 := run code jt cutsP h669.i h669.S
sym_walk wPN := run code jt cutsP hPN.i hPN.S
sym_walk wH694 := run code jt cutsP h694.i h694.S
sym_walk wH743 := run code jt cutsP h743.i h743.S

/-- `res`' bytes a leaf copies from the slot at `608(%rsp)`: byte `i` the frame's byte `616 + i`. -/
def copyOk (S : SState) : Bool :=
  (List.range 216).all fun i ↦ match findWrite 1 i S.mem with
    | some (.load r o n, t) => r == 0 && o + t == 616 + i && decide (t < n) && decide (n ≤ 8)
    | _ => false

theorem copy694 : copyOk wH694.S1 = true := by decide +kernel

/-- The frame's ranges `h669`'s leaf writes. -/
def limPN : List (Nat × Nat × Nat) := [(0, 24, 48), (0, 488, 616)]

/-! ## What the cuts past `Program::new` hold -/

section
variable [Kraken.Labels]

/-- The slot at `608(%rsp)`, `Program::new`'s result. -/
def SC.slotA (c : SC) : BitVec 64 := c.base + BitVec.ofNat 64 (slot 608)

/-- **`start`'s program** past the checks: the decoded program, the stacked bytecode. -/
def progOf (c : SC) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (stacked : Array Nat) : ProverAsm.Model.Shim.Program :=
  ⟨⟨prog, byPc, c.hd.mainFrame, w, (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
    ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩

/-- **After `Program::new`** (694): `start` leads to `restPN`; the witness `Vec` (ghosts `52` to
`54`) holds `w`; ghosts `101` to `106` the public input's words; by `Program::new`'s result, the
slot's word `0` the niche and `start` owning the witness's blocks, or the slot holding the program
(its hint map's entries in some order) and `start` owning its blocks and the witness's, `TABLES` built and none of its
buffers among these blocks. -/
def P694 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))),
    Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame) ∧ WitVec d.dmem g w ∧
    (∀ j < 6, (g (101 + j)).toNat = (inW c).getD (17 + j) 0) ∧
    match ProgramNew.programNewE prog with
    | .error _ => fieldOf d.dmem c.slotA 0 = 2 ^ 64 - 1 ∧
        SBaseP c (wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d ∧
        ∀ b ∈ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat, b ∉ Build.X64.gPowBlocks d.dmem
    | .ok stacked => fieldOf d.dmem c.slotA 0 ≠ 2 ^ 64 - 1 ∧ ∃ p' bl,
        HintPerm (progOf c prog byPc w stacked) p' ∧ shimRepr.programAt d.dmem c.slotA p' bl ∧
        SBaseP c (bl ++ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d ∧
        WordAt d.dmem (ProgramNew.tablesRegion.1 + 48#64) 4 0 ∧
        ∀ b ∈ bl ++ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat, b ∉ Build.X64.gPowBlocks d.dmem

/-- **After the witness's drop on `Program::new`'s failure** (743): for some oracle prefix `o`,
`start` fails with `BAD_PROGRAM`; `start` owns no block. -/
def P743 (c : SC) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o : List Bool, Leads (start c.hd c.ct) o (fail ProverAsm.Model.Shim.badProgram) ∧ SBaseP c [] d

end

section
variable [Host] {c : SC}

theorem inW_pi (c : SC) {j : Nat} (hj : j < 6) :
    (inW c).getD (17 + j) 0 = (publicInputWords c.x.input).getD j 0 := by
  have hl : (publicInputWords c.x.input).length = 6 := by simp [publicInputWords, limbWords]
  unfold inW
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
    List.getElem?_append_right (by simp)]
  simp

/-- **743**: the return with `res` the failure `BAD_PROGRAM`, the run's end. -/
theorem h743_final (h : SHyp c) (hp : Placed code c.k) : Ends c h743 (P743 c) := by
  intro g s hA
  refine At2.walk hp hA wH743 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨o, hlead, hb⟩ := hA.p
  have hrs : h743.rs.take 6 = baseRs := rfl
  have hw : writesWithin wH743.S0 [] = true := by decide +kernel
  obtain ⟨⟨hdf1, ⟨σ', hn1, -, hlf1, hth⟩, -, hhole1, hag1⟩, -, hsame⟩ :=
    leaf_base h h.got hrs hA hm hw (by decide +kernel) hb tabBlocks_static
  have hb1 : (h743.envAt c.k g s.data).base 1 = c.res :=
    Env.base_eq (base1 (rs_get hrs (by decide)) hA.fixed s.data _)
  have hno : ∀ a, ¬ InLim (h743.envAt c.k g s.data) [] a := fun a ⟨q, hq, _⟩ ↦ List.not_mem_nil hq
  have hcons : start c.hd c.ct o = .error ProverAsm.Model.Shim.badProgram := by
    have := (ProverAsm.Model.Shim.Leads.consumes_fail hlead) []
    rw [List.append_nil] at this
    exact this
  suffices hr : StartRes c o σ' st'.data.dmem from
    exit_final h hA hrs rfl (by decide +kernel) hb.1 hm hpc (lim := [])
      (by decide +kernel) (by decide) hn1 hth (startPost_of h hr)
      (leaves_of h hn1 (hlf1.same (fun _ _ ↦ hsame _ (hno _)) fun _ _ _ _ ↦ hsame _ (hno _)) hag1 hhole1 (fun _ hb ↦ absurd hb List.not_mem_nil)
        fun hne ↦ absurd (hr.niche hcons) hne)
  unfold StartRes
  rw [hcons]
  refine ⟨?_, ?_⟩
  · unfold fieldOf
    rw [word_bytes (x := BitVec.ofNat 64 18446744073709551615)]
    · rfl
    · intro i hi
      have hk := hA.m.known ⟨1, 0, 8, .lit 18446744073709551615⟩ (by decide) i hi
      rw [hb1] at hk
      rw [ProverAsm.Model.End.Repr.addr_add, hsame _ (hno _), show 8 * 0 + i = 0 + i by omega]
      exact hk
  · unfold fieldOf
    rw [word_low32 (x := BitVec.ofNat 64 2)]
    · rfl
    · intro i hi
      have hk := hA.m.known ⟨1, 8, 4, .lit 2⟩ (by decide) i hi
      rw [hb1] at hk
      rw [ProverAsm.Model.End.Repr.addr_add, hsame _ (hno _), show 8 * 1 + i = 8 + i by omega]
      exact hk

/-- `res`' bytes copied from the slot by a leaf whose writes over `res` copy it (`copyOk`). -/
theorem copy_of_match {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d d1 : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (A.env g d ret) S d1) (hc : copyOk S = true)
    (hmap : ∀ i < 216, (d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i))).isSome)
    (hmem0 : (A.env g d ret).mem0 = d.dmem) :
    ∀ i < 216, d1.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) := by
  intro i hi
  have hb1 := base1 (rs_get hrs (by decide)) hfx d ret
  have hb0 : (A.env g d ret).base 0 = c.base := Env.base_eq (base0 (rs_get hrs (by decide)) hfx d ret)
  have hi' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [hm.mem 1 c.res 296 hb1 i (by omega)]
  unfold memByte
  rcases hf : findWrite 1 i S.mem with _ | ⟨v, t⟩
  · rw [hf] at hi'
    cases hi'
  · rw [hf] at hi'
    cases v <;> try cases hi'
    rename_i r o n
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
    obtain ⟨⟨⟨rfl, hot⟩, htn⟩, hn8⟩ := hi'
    show some (byteOf ((A.env g d ret).load 0 o n) t) = _
    rw [byteOf_load htn hn8, hb0, hmem0, hot]
    cases hx : d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) with
    | none => have := hmap i hi; rw [hx] at this; cases this
    | some x => rfl

end

/-! ## 669 to `Program::new`'s call -/

section
variable [Host] {c : SC}

/-- **The facts before `Program::new`** in memory that agrees on the hint map's header (frame
bytes `616` to `664`) and on the blocks `start` owns. -/
theorem P669_frame {g : Nat → BitVec 64} {d d' : MachineData} (hP : P669 c g d)
    (hhdr : ∀ i, 616 ≤ i → i < 664 →
      d'.dmem.get? (c.base + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 i))
    (hag : ∀ b ∈ vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat, AgreeAt d.dmem d'.dmem b.1 b.2)
    (hb : SBase c (vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d') : P669 c g d' := by
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, -, hops, hmap, hwv, hpi⟩ := hP
  have hok : HintsTableOk d.dmem c.mapA := fun hm ↦
    (let ⟨_, _, _, _, _, hok, _⟩ := hmap.1 hm; hok) hm
  obtain ⟨hmap1, hHB⟩ := MapOk.frame hmap (fun i hi ↦ by
    show d'.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i) =
      d.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hhdr _ (by omega) (by omega))
    (fun b hb' ↦ hag b (List.mem_append_left _ (List.mem_append_right _ hb'))) hok
  obtain ⟨hwv1, hWB⟩ := WitVec.frame hwv fun b hb' ↦ hag b (List.mem_append_right _ hb')
  refine ⟨o, prog, byPc, w, hlead, h100, hlt, ?_, OpsVec.frame hops fun h0 ↦
    hag _ (List.mem_append_left _ (List.mem_append_left _ (vecBlock_mem h0))), hmap1, hwv1, hpi⟩
  rw [hHB, hWB]
  exact hb

/-- **669**: `RBX` (the instructions' capacity, below `2^63`) is not the niche; the compiled
program built at `480(%rsp)`, to `Program::new`'s call (693). -/
theorem h669_final (h : SHyp c) (hp : Placed code c.k) (hPN' : Ends c hPN (P669 c)) :
    Ends c h669 (P669 c) := by
  intro g s hA
  have hP := hA.p
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, hb, hops, hmap, hwv, hpi⟩ := hA.p
  have hrs : h669.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  refine At2.walk hp hA wH669 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨_, hc, _⟩ ↦ ?_, fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `RBX` the niche: the instructions' capacity is below `2^63`.
    exfalso
    have h33 : g 33 = BitVec.ofNat 64 18446744073709551615 := cmpEq_true hc.1
    have hcap : (g 33).toNat < 2 ^ 63 := hops.2.1.2.1
    rw [h33, BitVec.toNat_ofNat] at hcap
    exact absurd hcap (by decide)
  · -- The compiled program built: to 693.
    refine hPN' _ s1 (edge_step h hrs hA hb hm hpc (B := hPN) (P' := P669 c) (σs := []) (p := 6)
      (lim := limPN) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
    show P669 c g s1.data
    refine P669_frame hP (fun i h1 h2 ↦ hsame _ (frame_not_in h hrs hA.fixed (by omega) fun q hq ↦ by
        simp only [limPN, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨rfl, by simp only; omega⟩))
      (fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel)
        (let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi))) hb1

end

/-! ## `Program::new`'s call (693) -/

section
variable [Host] {c : SC}

/-- **693**: `Program::new` called on the compiled program at `480(%rsp)`; its return at 694
(or a stop). -/
theorem hPN_final (h : SHyp c) (hp : Placed code c.k)
    (C : StartCalleesCore c.rt c.S c.H)
    (h694e : Ends c h694 (P694 c)) : Ends c hPN (P669 c) := by
  have hTE := h.tail
  have hD := hTE.1
  have hSM := hTE.2.2.2.2.2.1
  intro g s hA
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, hb, hops, hmap, hwv, hpi⟩ := hA.p
  have hrs : hPN.rs.take 6 = baseRs := rfl
  have hA0 : hPN.rs[0]? = some (17, fsz + 8) := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  refine At2.walk hp hA wPN ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  -- The leaf: the return address pushed.
  have hw : writesWithin wPN.S0 [(0, 0, 8)] = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn1, ht1, hlf1, hth1⟩, hR1, hH1, hag1⟩ := hb1
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (o := 0) (by decide +kernel)
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 616 :=
    leaf_ptr0 hA0 hA.fixed hm (o := 616) (by decide +kernel)
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 488 :=
    leaf_ptr0 hA0 hA.fixed hm (o := 488) (by decide +kernel)
  have hsameF : ∀ i, 8 ≤ i → i < fsz + 8 →
      s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h8 hi ↦ hsame _ (frame_not_ret h hrs hA.fixed h8 hi)
  -- The blocks: the compiled program's `cbl`, the witness's `wbl`.
  set cbl := vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA
    with hcblD
  set wbl := wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hwblD
  have htodo : ∀ b ∈ cbl ++ wbl, b ∈ σ.live ∧ ProverX64V3Clmul.Shim.FreshB c.rc b ∧ 0 < b.2 :=
    fun b hb' ↦ let ⟨hl, hfr, _, hpos⟩ := ht1.2 b hb'; ⟨hl, hfr, hpos⟩
  have hsameB : ∀ b ∈ cbl ++ wbl, ∀ i < b.2,
      s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel) ((htodo b hb').2.1 i hi))
  have hlt64 : ∀ b ∈ cbl ++ wbl, b.2 < 2 ^ 64 := fun b hb' ↦
    Nat.lt_trans (hn1.2.1.2.2 b (htodo b hb').1).2.2.2.1 (by decide)
  have hcblT : TodoOk c.rc σ cbl s1.data.dmem s1.data.dmem :=
    ⟨ht1.1.sublist (List.sublist_append_left _ _), fun b hb' ↦ ht1.2 b (List.mem_append_left _ hb')⟩
  -- The compiled program's 128 bytes.
  set cbs := (List.range 128).map fun i ↦ (s.data.dmem.get? (c.base + BitVec.ofNat 64 (488 + i))).getD 0
    with hcbsD
  have hlen : cbs.length = 128 := by simp [hcbsD]
  have hbytesS : BytesAt s.data.dmem (c.base + BitVec.ofNat 64 488) cbs := by
    intro i hi
    rw [hlen] at hi
    simp only [hcbsD, List.getElem_map, List.getElem_range]
    rw [ProverAsm.Model.End.Repr.addr_add]
    have hm0 := held_kept hA.kept (held_frame h (show 488 + i < fsz + 8 by omega))
    cases hx : s.data.dmem.get? (c.base + BitVec.ofNat 64 (488 + i)) with
    | none => rw [hx] at hm0; cases hm0
    | some x => rfl
  have hbytes1 : BytesAt s1.data.dmem (c.base + BitVec.ofNat 64 488) cbs := fun i hi ↦ by
    rw [hlen] at hi
    rw [ProverAsm.Model.End.Repr.addr_add, hsameF _ (by omega) (by omega), ← ProverAsm.Model.End.Repr.addr_add]
    exact hbytesS i (by rw [hlen]; exact hi)
  have hW8 : ∀ X (v : Sym), slotW X v ∈ hPN.words → 480 ≤ X → X + 8 ≤ 608 →
      Repr.bsWord cbs (X - 480) 8 = (v.eval (hPN.envAt c.k g s.data)).toNat := by
    intro X v hX h1 h2
    rw [bsWord_of_bytes hbytesS (by rw [hlen]; omega), ProverAsm.Model.End.Repr.addr_add,
      show 488 + (X - 480) = slot X by unfold slot; omega]
    exact word_bytes fun i hi ↦ by rw [Repr.addr_add]; exact frame_bytes hA0 hA hX i hi
  have w0 : Repr.bsWord cbs 0 8 = (g 33).toNat := hW8 480 (.var 33) (by decide +kernel) (by omega) (by omega)
  have w8 : Repr.bsWord cbs 8 8 = (g 34).toNat := hW8 488 (.var 34) (by decide +kernel) (by omega) (by omega)
  have w16 : Repr.bsWord cbs 16 8 = (g 35).toNat := hW8 496 (.var 35) (by decide +kernel) (by omega) (by omega)
  have w24 : Repr.bsWord cbs 24 8 = 0 := hW8 504 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w40 : Repr.bsWord cbs 40 8 = 0 := hW8 520 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w48 : Repr.bsWord cbs 48 8 = 0 := hW8 528 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w64 : Repr.bsWord cbs 64 8 = 0 := hW8 544 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w72 : Repr.bsWord cbs 72 8 = (g 44).toNat := hW8 552 (.var 44) (by decide +kernel) (by omega) (by omega)
  have w80 : Repr.bsWord cbs 80 8 = (g 45).toNat := hW8 560 (.var 45) (by decide +kernel) (by omega) (by omega)
  have w96 : Repr.bsWord cbs 96 8 = (g 47).toNat := hW8 576 (.var 47) (by decide +kernel) (by omega) (by omega)
  have w120 : Repr.bsWord cbs 120 4 = c.hd.mainFrame := by
    rw [bsWord_of_bytes hbytesS (by rw [hlen]; omega), ProverAsm.Model.End.Repr.addr_add,
      word4_bytes (x := BitVec.ofNat 64 c.hd.mainFrame) fun i hi ↦ ?_]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
    · have hk := frame_bytes hA0 hA (X := 600) (n := 4) (v := .un .trunc .W32 (.var 100))
        (by decide +kernel) i hi
      rw [show 488 + 120 = slot 600 from rfl, Repr.addr_add, hk, ev_trunc32,
        byteOf_trunc32 _ hi]
      show some (byteOf (g 100) i) = _
      rw [show g 100 = BitVec.ofNat 64 c.hd.mainFrame by
        apply BitVec.eq_of_toNat_eq; rw [h100, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]]
  -- The hint map's header.
  have hfld : ∀ k, k < 6 → fieldOf s.data.dmem c.mapA k = (g (44 + k)).toNat := by
    intro k hk
    have := slot_field (X := 608) (k := k) (v := .var (44 + k)) hA0 hA (by
      interval_cases k <;> decide +kernel)
    exact this
  have hok : HintsTableOk s.data.dmem c.mapA := fun hm ↦
    (let ⟨_, _, _, _, _, hok, _⟩ := hmap.1 hm; hok) hm
  -- The buckets lie in the table's block, a live block.
  have hbuck : fieldOf s.data.dmem c.mapA 1 ≠ 0 → ∀ i ≤ fieldOf s.data.dmem c.mapA 1,
      Mapped s.data.dmem (Repr.bucketAt (fieldOf s.data.dmem c.mapA 0) i) 32 := by
    intro hm i hi
    obtain ⟨ctrl, t, mp, hraw, -, -, -, -, -, -⟩ := hmap.1 hm
    have hc0 : fieldOf s.data.dmem c.mapA 0 = ctrl.toNat := by
      have := hraw.ptr.2; rw [← this]; unfold fieldOf; simp
    have hc1 : fieldOf s.data.dmem c.mapA 1 = t.mask := hraw.mask.2
    have hT : (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16) ∈
        ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA := by
      unfold ProverAsm.Model.End.hintsBlocks
      rw [hc1, show BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 0) = ctrl by rw [hc0]; simp]
      simp only [show t.mask ≠ 0 from hc1 ▸ hm, ↓reduceIte]
      exact List.mem_append_right _ List.mem_cons_self
    have hTl := htodo _ (List.mem_append_left _ (List.mem_append_right _ hT))
    have hmT := (hn1.2.1.2.2 _ hTl.1).1
    rw [hc1] at hi
    intro j hj
    unfold Repr.bucketAt
    rw [hc0, BitVec.ofNat_toNat, BitVec.setWidth_eq, bucket_addr ctrl hi, Repr.addr_add,
      ← hsameB _ (List.mem_append_left _ (List.mem_append_right _ hT)) _ (by
        have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
        simp only; omega)]
    exact hmT _ (by
      have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
      simp only; omega)
  have hTnw' : fieldOf s.data.dmem c.mapA 1 ≠ 0 →
      NoWrap (BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 0) -
        BitVec.ofNat 64 (32 * (fieldOf s.data.dmem c.mapA 1 + 1)))
        (33 * (fieldOf s.data.dmem c.mapA 1 + 1) + 16) := fun hm ↦ by
    have hT : (BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 0) -
        BitVec.ofNat 64 (32 * (fieldOf s.data.dmem c.mapA 1 + 1)),
        33 * (fieldOf s.data.dmem c.mapA 1 + 1) + 16) ∈ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA := by
      unfold ProverAsm.Model.End.hintsBlocks
      simp only [hm, ↓reduceIte]
      exact List.mem_append_right _ List.mem_cons_self
    exact (hn1.2.1.2.2 _ (htodo _ (List.mem_append_left _ (List.mem_append_right _ hT))).1).2.1
  obtain ⟨hs, hperm, hHA⟩ := MapOk.hintsAt hmap hbuck hTnw'
  rw [hfld 0 (by omega), hfld 1 (by omega), hfld 3 (by omega)] at hHA
  -- The compiled program's blocks and facts through the restriction.
  have hHB : ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA =
      Repr.hintsBlocks s.data.dmem (g 44).toNat (g 45).toNat (g 47).toNat := by
    rw [hintsBlocks_bridge, hfld 0 (by omega), hfld 1 (by omega), hfld 3 (by omega)]
  have hRs : ∀ b ∈ cbl, ∀ i < b.2, (Repr.restrict s.data.dmem cbl).get? (b.1 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦
    Repr.restrict_of_mem hb' hi (Nat.lt_trans hi (hlt64 b (List.mem_append_left _ hb')))
  obtain ⟨hHAr, hHBr⟩ := HintsAt.frame hHA (fun b hb' i hi ↦ hRs b (by
    rw [hcblD, hHB]; exact List.mem_append_right _ hb') i hi)
  have hcbS : cbl = Repr.compiledBlocks cbs (Repr.restrict s.data.dmem cbl) := by
    unfold Repr.compiledBlocks
    rw [w0, w8, w72, w80, w96, hHBr, ← hHB]
  have hcaS : Repr.CompiledAt (Repr.restrict s.data.dmem cbl) cbs prog hs := by
    refine ⟨by rw [w16]; exact hops.1, ?_, w24, w40, w48, w64, by rw [w72, w80, w96]; exact hHAr⟩
    rw [w0, w8]
    exact VecBody.frame hops.2.1 (fun h0 i hi ↦ (hRs _ (List.mem_append_left _ (vecBlock_mem h0)) i hi))
      fun _ _ hae hop ↦ OpAt.frame hae hop
  have hres1 : Repr.restrict s1.data.dmem cbl = Repr.restrict s.data.dmem cbl :=
    Repr.restrict_congr fun b hb' i hi ↦ hsameB b (List.mem_append_left _ hb') i hi
  -- The hint map's header at byte `72` of the compiled program.
  have hHok1 : HintsTableOk s1.data.dmem (c.base + BitVec.ofNat 64 488 + 72#64) := by
    refine (hints_congr (B := ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
      (fun b hb' i hi ↦ hsameB b (List.mem_append_left _ (List.mem_append_right _ hb')) i hi) (fun _ hx ↦ hx)
      (fun k hk ↦ ?_) hok).2
    rw [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, fieldOf_bytes hbytes1 (o := 72) (k := k) (by omega),
      hfld k (by omega)]
    interval_cases k
    · exact hW8 552 (.var 44) (by decide +kernel) (by omega) (by omega)
    · exact hW8 560 (.var 45) (by decide +kernel) (by omega) (by omega)
    · exact hW8 568 (.var 46) (by decide +kernel) (by omega) (by omega)
    · exact hW8 576 (.var 47) (by decide +kernel) (by omega) (by omega)
  have hpre := programNew_pre h hn1 hlf1 hk1 hrsp1 hdf1 hag1 hcblT hrdi hrsi hlen hbytes1
    (by rw [hres1]; exact hcbS) (by rw [hres1]; exact hcaS) (Nat.lt_trans hops.2.2 (by decide)) hHok1
  -- The call.
  have hTnw := static_nw h (List.mem_append_left _ tablesRegion_mem)
  have hGT : ∀ a, InRange ProgramNew.tablesRegion.1 56 a → c.SM a := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 ha
    exact hSM i hi
  have hGC : ∀ a, InRegions cbl a → c.rc.Fresh a := fun a ⟨b, hb', ha⟩ ↦ by
    have hbl := htodo b (List.mem_append_left _ hb')
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn1.2.1.2.2 b hbl.1).2.1 ha
    exact hbl.2.1 i hi
  have hG : ∀ a, (InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) → c.rc.Fresh a ∨ c.SM a :=
    fun a ha ↦ ha.elim (fun ht ↦ .inr (hGT a ht)) fun hc ↦ .inl (hGC a hc)
  have hWF : ∀ a, (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨ InRange (c.base + BitVec.ofNat 64 488) 128 a) →
      InRange c.base (fsz + 8) a := by
    rintro a (ha | ha)
    · exact inFrame_ofs h (o := 616) (by omega) ha
    · exact inFrame_ofs h (o := 488) (by omega) ha
  have hWlim : ∀ a, (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨ InRange (c.base + BitVec.ofNat 64 488) 128 a) →
      InLim (hPN.envAt c.k g s.data) [(0, 488, 832)] a := by
    rintro a (ha | ha)
    · exact inLim_frame h hrs hA.fixed (lo := 488) (hi := 832) (by omega) (by omega) (by omega) ha
    · exact inLim_frame h hrs hA.fixed (lo := 488) (hi := 832) (by omega) (by omega) (by omega) ha
  -- A block of `start`'s other than the compiled program's is kept by the call.
  have hkeepW : ∀ {σ' : RtState} {W Gr : BitVec 64 → Prop} {s2 : MachineState},
      RtPostGive c.rt c.S σ σ' W Gr s1.data s2.data →
      (∀ a, W a → InRange c.base (fsz + 8) a ∨ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) →
      ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro σ' W Gr s2 hrp hW b hb' i hi
    have hbw := htodo b (List.mem_append_right _ hb')
    refine block_kept h hn1 hrsp1 hrp hbw.1 hbw.2.1 (fun j hj hx ↦ ?_) i hi
    rcases hW _ hx with hx | hx | ⟨b', hb'', hx⟩
    · exact frame_not_fresh h hx (hbw.2.1 j hj)
    · obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 hx
      exact (static_byte h (List.mem_append_left _ tablesRegion_mem) hk).2.1 (he ▸ hbw.2.1 j hj)
    · have hne : b ≠ b' := fun he ↦ List.disjoint_of_nodup_append ht1.1 hb'' (he ▸ hb')
      have hbl' := htodo b' (List.mem_append_left _ hb'')
      obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn1.2.1.2.2 b' hbl'.1).2.1 hx
      exact live_apart hn1.2.1 hbw.1 hbl'.1 hne hj hk he
  have hspec := fun m hm ↦ (C.programNew σ cbs prog hs cbl m hm).mono fun _ hq ↦
    hq.imp_right allocAbort_of_stop
  refine (At2.callS (Stp := ProverX64V3Clmul.Runtime.AllocAbort) hA hm hpc
    (Pc := ProgramNew.ProgramNewPre c.rt c.S σ cbs prog hs cbl)
    (Qc := ProgramNew.ProgramNewPostTab c.rt c.S σ cbs prog cbl)
    hspec hpre (B := h694) rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 488, 832)]) (cp := [])
    (Rc := Rc c σ (fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) s1.data)
    (by decide +kernel) fun s2 hq ↦ ?_).bind fun s2 h2 ↦
      h2.elim (fun hA2 ↦ h694e _ s2 hA2) fun hs ↦ .done _ (.inr hs)
  unfold ProgramNew.ProgramNewPostTab at hq
  dsimp only at hq
  obtain ⟨hpost, hH2⟩ := hq
  rw [hrdi, hrsi] at hpost
  obtain ⟨σ', hdf2, htab2, hsn2, hfr2, hnb2, hcase⟩ := hpost
  have hgC : gC [] [] [] (hPN.envAt c.k g s.data) s2.data = g := rfl
  -- The statics but `TABLES`' 56 bytes are kept: `TABLES`' buffers at the entry, the random statics.
  have hstk : ∀ {W Gr : BitVec 64 → Prop}, RtPostGive c.rt c.S σ σ' W Gr s1.data s2.data →
      (∀ a, W a → (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨
        InRange (c.base + BitVec.ofNat 64 488) 128 a) ∨ InRange ProgramNew.tablesRegion.1 56 a ∨
        InRegions cbl a) → StKept c (Build.X64.gPowBlocks c.m0.dmem) s2.data.dmem := by
    intro W Gr hrp hW
    have hkeep : ∀ a, (s1.data.dmem.get? a).isSome → ¬ c.rc.Fresh a → ¬ scratchRet c.m0 (c.S + fsz) a →
        ¬ InRange ProgramNew.tablesRegion.1 56 a → s2.data.dmem.get? a = s1.data.dmem.get? a := fun a hm hf hs ht ↦ by
      refine hrp.2.2.2.1 a fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx
      · exact hf (hn1.2.2.2 _ hx)
      · unfold scratch at hx
        rw [hrsp1] at hx
        exact hs ((stack_scratch h).mp (below_stack h hx))
      · rcases hW a hx with hx | hx | hx
        · exact hs (frame_scratch h (hWF a hx))
        · exact ht hx
        · exact hf (hGC a hx)
      · rw [Option.isNone_iff_eq_none.mp hx] at hm
        cases hm
    refine ⟨fun r hr i hi ↦ ?_, hag1.2.congr (fun a ha ↦ ?_) fun a ha ↦ ?_⟩
    · have hrs := tabBlocks_static r hr
      obtain ⟨hm, hf, hs, -, -⟩ := static_byte h hrs hi
      rw [← hag1.1 r hrs i hi]
      refine hkeep _ (by rw [hag1.1 r hrs i hi]; exact hm) hf hs fun ht ↦ ?_
      -- a buffer is live at the entry, so off `TABLES`
      have hl := ProgramNew.gPowBlocks_live (h.statics.2.1 c.m0.dmem fun _ _ _ _ ↦ rfl).1 hr
      exact not_inRange_of_apart (hTE.2.2.1 r hl) (h.rtpre.2.2.1.2.2 r hl).2.1 hTnw.1 hi ht
    · obtain ⟨-, hf, hs, -⟩ := keys_byte h ha
      obtain ⟨r, hr, hin⟩ := id ha
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (h.keys.2.2.2.1 r hr).2.1 hin
      exact hkeep _ (hag1.2.1 r hr i hi) hf hs fun ht ↦
        h.keys.2.2.2.2.2.1 _ ha ⟨_, tables_static, ht⟩
    · obtain ⟨hm, hf, hs⟩ := reads_byte h ha
      exact hkeep _ (hk1.getRt (fun ho ↦ hf (.inl ho)) hm) hf hs fun ht ↦ (h.reads _ ha).1 (hGT _ ht)
  -- What both cases give: the call's effect, the witness kept, the runtime after it.
  have hcommon : ∀ {W Gr : BitVec 64 → Prop}, RtPostGive c.rt c.S σ σ' W Gr s1.data s2.data → (∀ a, Gr a → InRegions cbl a) →
      (∀ p, σ'.own p → σ.own p ∨ (s1.data.dmem.get? p).isNone ∨ InRegions cbl p) →
      (∀ a, W a → (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨
        InRange (c.base + BitVec.ofNat 64 488) 128 a) ∨ InRange ProgramNew.tablesRegion.1 56 a ∨
        InRegions cbl a) →
      CallEff (hPN.envAt c.k g s.data) c.Out c.m0 h694 g 6 [(0, 488, 832)]
          (Rc c σ (fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) s1.data)
          s1.data s2.data (rtRel c.σ₀.own) ∧
        RtNow c.rc σ' s2.data.dmem ∧ SameThreads c.σ₀ σ' ∧
        StKept c (Build.X64.gPowBlocks c.m0.dmem) s2.data.dmem ∧
        (∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = c.m0.dmem.get? p) ∧
        HoleKept c.m0 s2.data ∧ WitVec s2.data.dmem g w ∧
        wBlocks s2.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat = wbl ∧
        ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
          s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro W Gr hrp hGr hown hW
    have hce := callEff_give h hrs rfl hA hrp hn1.2.2.2 hk1 hrsp1 (clim := [(0, 488, 832)])
      (G := fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a)
      (fun a ha ↦ (hW a ha).elim (fun hf ↦ .inl (hWlim a hf)) .inr) hG (fun a ha ↦ ⟨.inr (hGr a ha), hGC a (hGr a ha)⟩)
      (fun r _ _ h6 hr ↦ absurd (regions_lt hr) (by show ¬ r < 6; omega)) (B := h694) (g' := g) (p := 6)
    have hwk : ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
      rw [hkeepW hrp (fun a ha ↦ (hW a ha).elim (fun hf ↦ .inl (hWF a hf)) .inr) b hb' i hi,
        hsameB b (List.mem_append_right _ hb') i hi]
    obtain ⟨hwv2, hWB2⟩ := WitVec.frame hwv fun b hb' i hi ↦ hwk b hb' i hi
    refine ⟨hce, rtNow_post hrp hn1.2.2.2 hk1 fun a ho _ hno hm ↦ ?_,
      ⟨hrp.threads.1.trans hth1.1, hrp.threads.2.trans hth1.2⟩, hstk hrp hW,
      areas_kept h hn1 hk1 hrsp1 hrp (fun a ha ↦ ?_) hR1, hH1.trans hH2, hwv2, hWB2, hwk⟩
    · rcases hown a ho with h' | h' | ⟨b, hb', hin⟩
      · exact absurd h' hno
      · rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
      · -- a byte of a block of `cbl`, which the failure gives back: fresh
        have hbt := htodo b (List.mem_append_left _ hb')
        obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn1.2.1.2.2 b hbt.1).2.1 hin
        exact hbt.2.1 i hi
    · rcases hW a ha with hf | ht | hc
      · exact .inl (hWF a hf)
      · exact .inr (.inl (hGT a ht))
      · exact .inr (.inr (hGC a hc))
  have hbd : ∀ q ∈ h694.bounds, (q.1.eval (h694.envAt c.k g s2.data)).toNat < q.2 := by
    intro q hq
    have henv : (h694.envAt c.k g s2.data).base 0 = g 17 :=
      Env.base_eq (n := fsz + 8) (by show (h694.regions _)[0]? = _; rw [Cut.regions_get]; rfl)
    change q ∈ alignB at hq
    simp only [alignB, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact align_ok h hD hA.fixed _ henv (by decide) (by decide)
  have hcv : (hPN.dirty ++ [(0, 0, 8)] ++ [(0, 488, 832)]).all (covered [] (exOf [] []) hPN h694) = true := by
    decide +kernel
  have hdirty : ∀ a, InLim (hPN.envAt c.k g s.data) (hPN.dirty ++ [(0, 0, 8)] ++ [(0, 488, 832)]) a ∨ False →
      InLim (h694.envAt c.k g s2.data) h694.dirty a ∨ False ∨ c.Out a ∨ Unm c.m0 a := fun a h' ↦
    .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ s2.data) hcv (h'.elim id False.elim))
  rw [hgC]
  have hwnd : wbl.Nodup := ht1.1.sublist (List.sublist_append_right _ _)
  have hwnc : ∀ b ∈ wbl, b ∉ cbl := fun b hb' hc ↦ List.disjoint_of_nodup_append ht1.1 hc hb'
  -- `TABLES` and the live blocks after the call.
  have hgb : Build.X64.gPowBlocks s1.data.dmem = Build.X64.gPowBlocks c.m0.dmem :=
    gPowBlocks_congr (hag1.1 _ (List.mem_append_left _ tablesRegion_mem))
  have hLT : ∀ {T : List HeapBlock}, (∀ b ∈ c.σ₀.live, b ∈ σ'.live) → (∀ b ∈ cbl ++ wbl, b ∈ σ'.live → b ∈ T) →
      ProgramNew.NewLiveIn σ σ' s2.data.dmem T → LiveTab c T s2.data.dmem σ' := fun hk0 hold hnl ↦
    ⟨⟨hk0, fun b hb' ↦ by
        by_cases hbo : b ∈ σ.live
        · exact (hlf1.2 b hbo).imp_right (And.imp_right fun h' ↦ List.mem_append_left _ (hold b h' hb'))
        · exact .inr ⟨fun i hi ↦ fresh_of_new hn1 hk1 (hnb2 b hb' hbo i hi), List.mem_append.mpr (hnl b hb' hbo)⟩⟩, htab2,
      ProgramNew.TabSince.trans (.inl (hag1.1 _ (List.mem_append_left _ tablesRegion_mem))) hsn2, fun b hb' ↦
        (hfr2 b hb').imp (fun h' ↦ by rwa [hgb] at h') fun h' h0 ↦ h' (hlf1.1 b h0)⟩
  have hoT : ∀ b ∈ cbl ++ wbl, b ∉ Build.X64.gPowBlocks s2.data.dmem := fun b hb' hT ↦ by
    have hbo := htodo b hb'
    rcases hfr2 b hT with h' | h'
    · rw [hgb] at h'
      exact (static_byte h (tabBlocks_static b h') hbo.2.2).2.1 (hbo.2.1 0 hbo.2.2)
    · exact h' hbo.1
  cases hpe : ProgramNew.programNewE prog with
  | error e =>
    rw [hpe] at hcase
    obtain ⟨hrp, hown, hniche, -, hgone, hkeep, hnl⟩ := hcase
    obtain ⟨hce, hn2, hth2, hst2, hR2, hH, hwv2, hWB2, hwk⟩ := hcommon hrp (fun _ h ↦ h) hown fun a ha ↦ by
      rcases ha with (hf | hf | ht) | hc
      · exact .inl (.inl hf)
      · exact .inl (.inr hf)
      · exact .inr (.inl ht)
      · exact .inr (.inr hc)
    refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide +kernel),
      fun _ hq ↦ (List.not_mem_nil hq).elim, hbd, hdirty, o, prog, byPc, w, hlead, hwv2, hpi, ?_⟩
    rw [hpe]
    refine ⟨hniche, ?_⟩
    rw [hWB2]
    refine ⟨⟨hdf2, ⟨σ', hn2, ⟨hwnd, fun b hb' ↦ ?_⟩, hLT (fun b hb' ↦ hkeep b (hlf1.1 b hb') fun hc ↦ ?_)
        (fun b hb' hl ↦ (List.mem_append.mp hb').resolve_left fun hc ↦ hgone b hc hl)
        fun b hl hn ↦ (hnl b hl hn).imp_left fun h' ↦ absurd h' List.not_mem_nil, hth2⟩, hR2, hH,
      hst2⟩, fun b hb' ↦ hoT b (List.mem_append_right _ hb')⟩
    swap
    · obtain ⟨-, hf, hpos⟩ := htodo b (List.mem_append_left _ hc)
      exact fresh_not_live0 h hf hpos hb'
    obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_right _ hb')
    exact ⟨hkeep b hl (hwnc b hb'), hfr, fun _ _ ↦ rfl, hpos⟩
  | ok stacked =>
    rw [hpe] at hcase
    obtain ⟨hrp, hne, hw0, bs, nbl, hlenb, hbs, htake, hnbl, hst, hown, hkeepL, hnl, hnbT⟩ := hcase
    obtain ⟨hce, hn2, hth2, hst2, hR2, hH, hwv2, hWB2, hwk⟩ := hcommon (hrp.1.give fun _ ↦ False) (fun _ h ↦ h.elim)
      (fun p hp ↦ (hrp.2 p hp).elim .inl fun h' ↦ .inr (.inl h')) fun a ha ↦ by
      rcases ha with hf | hf | ht
      · exact .inl (.inl hf)
      · exact .inl (.inr hf)
      · exact .inr (.inl ht)
    refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide +kernel),
      fun _ hq ↦ (List.not_mem_nil hq).elim, hbd, hdirty, o, prog, byPc, w, hlead, hwv2, hpi, ?_⟩
    rw [hpe]
    -- The compiled program's blocks, kept.
    have hck : ∀ b ∈ cbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
      have hbl := htodo b (List.mem_append_left _ hb')
      rw [block_kept h hn1 hrsp1 (hrp.1.give fun _ ↦ False) hbl.1 hbl.2.1 (fun j hj hx ↦ ?_) i hi,
        hsameB b (List.mem_append_left _ hb') i hi]
      rcases hx with hx | hx | hx
      · exact frame_not_fresh h (inFrame_ofs h (o := 616) (by omega) hx) (hbl.2.1 j hj)
      · exact frame_not_fresh h (inFrame_ofs h (o := 488) (by omega) hx) (hbl.2.1 j hj)
      · obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 hx
        exact (static_byte h (List.mem_append_left _ tablesRegion_mem) hk).2.1 (he ▸ hbl.2.1 j hj)
    have hnblL : ∀ b ∈ nbl, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ i < b.2,
        σ.own (b.1 + BitVec.ofNat 64 i) ∨ (s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
      fun b hb' ↦ let ⟨hpos, hl, hi⟩ := hown.2 b hb'; ⟨hl, hpos, hi⟩
    have hlt' : ∀ b ∈ cbl ++ nbl, b.2 < 2 ^ 64 := by
      intro b hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact hlt64 b (List.mem_append_left _ hb')
      · exact Nat.lt_trans (hn2.2.1.2.2 b (hnblL b hb').1).2.2.2.1 (by decide)
    have hHok : HintsTableOk s2.data.dmem (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 72) := by
      refine (hints_congr (B := ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
        (fun b hb' i hi ↦ hck b (List.mem_append_right _ hb') i hi) (fun _ hx ↦ hx)
        (fun k hk ↦ ?_) hok).2
      rw [fieldOf_bytes hbs (o := 72) (k := k) (by omega), bsWord_take htake (by omega), hfld k (by omega)]
      interval_cases k
      · exact hW8 552 (.var 44) (by decide +kernel) (by omega) (by omega)
      · exact hW8 560 (.var 45) (by decide +kernel) (by omega) (by omega)
      · exact hW8 568 (.var 46) (by decide +kernel) (by omega) (by omega)
      · exact hW8 576 (.var 47) (by decide +kernel) (by omega) (by omega)
    refine ⟨hne, ⟨⟨prog, hs, c.hd.mainFrame, w, (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
      ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩, cbl ++ nbl, ⟨hs, hperm, rfl⟩,
      programAt_new (d0 := s.data.dmem) hcaS hcbS w120 (fun b hb' i hi ↦ hck b hb' i hi) hlenb hbs
        htake hnbl hst hlt' hHok, ?_⟩
    rw [hWB2]
    -- The blocks `start` owns: the compiled program's, the new ones, the witness's.
    have hnew : ∀ b ∈ nbl, b ∉ cbl ++ wbl := fun b hb' hold ↦ by
      obtain ⟨-, hpos, hi⟩ := hnblL b hb'
      have hbo := htodo b hold
      rcases hi 0 hpos with ho | hu
      · exact hn1.2.1.1 b hbo.1 0 hpos ho
      · have := (hn1.2.1.2.2 b hbo.1).1 0 hpos
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
    have hnd : (cbl ++ nbl ++ wbl).Nodup := by
      have h1 : (nbl ++ (cbl ++ wbl)).Nodup :=
        List.nodup_append.mpr ⟨hown.1, ht1.1, fun a ha b hb' hab ↦ hnew a ha (hab ▸ hb')⟩
      have hp : (cbl ++ nbl ++ wbl).Perm (nbl ++ (cbl ++ wbl)) := by
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      exact hp.nodup_iff.mpr h1
    refine ⟨⟨hdf2, ⟨σ', hn2, ⟨hnd, fun b hb' ↦ ?_⟩, hLT (fun b hb' ↦ hkeepL b (hlf1.1 b hb'))
      (fun b hb' _ ↦ (List.mem_append.mp hb').elim (fun h' ↦ List.mem_append_left _ (List.mem_append_left _ h'))
        (List.mem_append_right _))
      fun b hl hn ↦ (hnl b hl hn).imp_left fun h' ↦ List.mem_append_left _ (List.mem_append_right _ h'), hth2⟩, hR2, hH, hst2⟩, hw0,
      fun b hb' ↦ ?_⟩
    swap
    · rcases List.mem_append.mp hb' with hb' | hb'
      · rcases List.mem_append.mp hb' with hb' | hb'
        · exact hoT b (List.mem_append_left _ hb')
        · exact hnbT b hb'
      · exact hoT b (List.mem_append_right _ hb')
    rcases List.mem_append.mp hb' with hb' | hb'
    · rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_left _ hb')
        exact ⟨hkeepL b hl, hfr, fun _ _ ↦ rfl, hpos⟩
      · obtain ⟨hl, hpos, hi⟩ := hnblL b hb'
        exact ⟨hl, fun i hi' ↦ fresh_of_new hn1 hk1 (hi i hi'), fun _ _ ↦ rfl, hpos⟩
    · obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_right _ hb')
      exact ⟨hkeepL b hl, hfr, fun _ _ ↦ rfl, hpos⟩

end

section
variable [Host] {c : SC}

/-- **694**: the slot's niche word, then the witness's drop and `BAD_PROGRAM`; else the program
copied into `res` and the return, the run's end. -/
theorem h694_final (h : SHyp c) (hp : Placed code c.k)
    (C : StartCalleesCore c.rt c.S c.H) : Ends c h694 (P694 c) := by
  intro g s hA
  obtain ⟨o, prog, byPc, w, hlead, hwv, hpi, hcase⟩ := hA.p
  have hrs : h694.rs.take 6 = baseRs := rfl
  have hA0 : h694.rs[0]? = some (17, fsz + 8) := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hb0 : (h694.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have hslot : (Sym.load 0 616 8).eval (h694.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf s.data.dmem c.slotA 0) := by
    show (h694.envAt c.k g s.data).load 0 616 8 = _
    rw [Callees.load8, hb0]
    unfold fieldOf SC.slotA
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hflt : fieldOf s.data.dmem c.slotA 0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  refine At2.walk hp hA wH694 ⟨rfl, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The slot's niche: `Program::new` failed.
    have hn : fieldOf s.data.dmem c.slotA 0 = 2 ^ 64 - 1 := by
      have e := cmpEq_true hc.1
      rw [hslot] at e
      exact niche_of_eq hflt (N := 18446744073709551615) rfl e
    cases hpe : ProgramNew.programNewE prog with
    | ok stacked =>
      rw [hpe] at hcase
      exact absurd hn hcase.1
    | error e =>
      rw [hpe] at hcase
      obtain ⟨-, hb, hwT⟩ := hcase
      have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 :=
        leaf_ptr0 hA0 hA.fixed hm (o := 24) (by decide +kernel)
      have hfw : ∀ k, k < 3 → fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) k = (g (52 + k)).toNat := by
        intro k hk
        exact slot_field (X := 16) (k := k) (v := .var (52 + k)) hA0 hA (by interval_cases k <;> decide +kernel)
      have hwok : WitnessVecOk s.data.dmem (c.base + BitVec.ofNat 64 24) :=
        witnessVecOk_of (by rw [hfw 2 (by omega), hfw 0 (by omega)]; exact hwv.2.2.1)
          (by rw [hfw 1 (by omega), hfw 2 (by omega)]; exact hwv.2.2.2.2)
      have hwbl : wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat =
          wBlocks s.data.dmem (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 1)
            (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 2)
            (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 0) := by
        rw [hfw 0 (by omega), hfw 1 (by omega), hfw 2 (by omega)]
      refine (give_callL h hrs rfl rfl hA (LiveTab c []) hb hm hpc (B := h743) rfl (lim := [(0, 0, 8), (1, 0, 12)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
        (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
        (G := wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) (todo' := [])
        (fun b hb' ↦ hb') List.nodup_nil (fun b hb' ↦ absurd hb' List.not_mem_nil)
        (fun σ ↦ C.witnessVecDrop σ _)
        (fun σ hn ht hpre hdf hk hrsp hsame ↦ witDropAt_pc h (o := 24) rfl (by omega) (by omega) hrs hA
          (fun b hb' ↦ hb') ht.1 hwok (by rw [hwbl]; exact wBlocks_free _ _)
          (fun r hr ↦ by rw [hwbl]; exact wBlocks_reads hwok r hr) (by decide +kernel)
          (fun i h1 h2 ↦ frame_not_in1 h hrs hA.fixed (by omega) fun q hq ↦ by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl
            · exact .inr ⟨rfl, .inl (by simp only; omega)⟩
            · exact .inl ⟨rfl, by simp only; omega⟩)
          hrdi σ hn ht hpre hdf hk hrsp hsame)
        (fun s2 hb2 _ _ ↦ ⟨o, start_bad hlead hpe, hb2⟩) tabBlocks_static
        (fun σ σ' d' hl h1 h2 h3 h4 hn' hS hF ↦ hl.gives h h1 h2 h3 h4 (fun b hb' ↦ .inl hb') hwT hn' (hS _ tables_static) fun b hb' ↦ by
          have hbl := ProgramNew.gPowBlocks_live hl.2.1 hb'
          rcases hl.2.2.2 b hb' with h0 | h0
          · exact hS b (tabBlocks_static b h0)
          · exact hF b hbl (fun hg ↦ hwT b hg hb') ((hl.1.2 b hbl).resolve_left h0).1)).bind fun s2 h2 ↦ h743_final h hp _ s2 h2
  · -- Not the niche: the program copied into `res`, the return.
    have hn : fieldOf s.data.dmem c.slotA 0 ≠ 2 ^ 64 - 1 := by
      have e := cmpEq_false hc.1
      rw [hslot] at e
      exact niche_ne (N := 18446744073709551615) rfl e
    cases hpe : ProgramNew.programNewE prog with
    | error e =>
      rw [hpe] at hcase
      exact absurd hcase.1 hn
    | ok stacked =>
      rw [hpe] at hcase
      obtain ⟨hne, p', bl, hperm, hprog, hb, hw0, hblT⟩ := hcase
      have hw : writesWithin wH694.S1 [(1, 0, 296)] = true := by decide +kernel
      obtain ⟨⟨hdf1, ⟨σ', hn1, ht1, ⟨hlf1, htab, hsn, htf⟩, hth⟩, -, hhole1, hag1⟩, -, hsame⟩ :=
        leaf_base h h.got hrs hA hm hw (by decide +kernel) hb tabBlocks_static
      have hres1 : (h694.envAt c.k g s.data).regions[1]? = some (c.res, 296) :=
        base1 (rs_get hrs (by decide)) hA.fixed s.data _
      have hfr : ∀ b ∈ bl ++ wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, ∀ i < b.2,
          s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
        fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel)
          (let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi))
      have hcopy := copy_of_match hrs hA.fixed hm copy694
        (fun i hi ↦ held_kept hA.kept (held_frame h (by omega))) rfl
      have hprog1 : shimRepr.programAt s1.data.dmem c.res p' bl :=
        ProgramRepr.programAt_copy hprog (fun i hi ↦ by
          show _ = s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
          rw [Repr.addr_add]
          exact hcopy i hi) fun b hb' i hi ↦ hfr b (List.mem_append_left _ hb') i hi
      obtain ⟨hwv1, hWB⟩ := WitVec.frame hwv fun b hb' i hi ↦ hfr b (List.mem_append_right _ hb') i hi
      have hword : ∀ (k : Nat) (v : Sym), (∀ i < 8, findWrite 1 (8 * k + i) wH694.S1.mem = some (v, i)) →
          8 * k + 8 ≤ 296 → fieldOf s1.data.dmem c.res k = (v.eval (h694.envAt c.k g s.data)).toNat :=
        fun k v hv hk ↦ by
          rw [← field_shift]
          exact written_word hm hres1 hk hv
      have f27 := hword 27 (.var 52) (by decide +kernel) (by omega)
      have f28 := hword 28 (.var 53) (by decide +kernel) (by omega)
      have f29 := hword 29 (.var 54) (by decide +kernel) (by omega)
      have f30 := hword 30 (.ptr 3 0) (by decide +kernel) (by omega)
      have hcons : start c.hd c.ct o = .ok (progOf c prog byPc w stacked, []) := start_ok hlead hpe
      have hf0 : fieldOf s1.data.dmem c.res 0 = fieldOf s.data.dmem c.slotA 0 := by
        unfold fieldOf
        refine ProverAsm.Model.End.wordOf_shift fun t ht ↦ ?_
        rw [Repr.addr_add, Repr.addr_add, Nat.mul_zero, Nat.zero_add, hcopy t (by omega)]
        unfold SC.slotA
        rw [Repr.addr_add]
      -- The leaf writes `res`: neither `TABLES` nor its buffers, at the entry's places or fresh.
      have hstat : ∀ r ∈ staticsIn c.m0.dmem, ∀ i < r.2, s1.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
          s.data.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ hsame _ fun hl ↦
        (writable_lim h h.got hrs hA.fixed (by decide +kernel) hl).2.2.2.1 ⟨r, hr, i, hi, rfl⟩
      have hbT : ∀ b ∈ Build.X64.gPowBlocks s.data.dmem, ∀ i < b.2, s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
          s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
        rcases htf b hb' with h0 | h0
        · exact hstat b (tabBlocks_static b h0) i hi
        · have hfb := ((hlf1.2 b (ProgramNew.gPowBlocks_live htab hb')).resolve_left h0).1
          exact hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel) (hfb i hi))
      have hT1 := hstat _ tables_static
      have hgb : Build.X64.gPowBlocks s1.data.dmem = Build.X64.gPowBlocks s.data.dmem := ProgramNew.gPowBlocks_frame hT1
      suffices hr : StartRes c o σ' s1.data.dmem from
        .done _ (exit_final h hA hrs rfl (by decide +kernel) hb.1 hm hpc (lim := [(1, 0, 296)])
          (by decide +kernel) (by decide) hn1 hth (startPost_of h hr)
          (leaves_of h hn1 (LiveTab.same ⟨hlf1, htab, hsn, htf⟩ hT1 hbT) hag1 hhole1
            (fun b hb' ↦ ⟨by rw [hf0]; exact hne, by
              unfold startBlocks
              rw [f27, f28, f29, ← hprog1.2.2]
              show b ∈ bl ++ wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat
              rw [hWB]
              exact hb'⟩) fun _ ↦
            ⟨wordAt_same hw0 fun i hi ↦ by
                rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, Repr.addr_add]
                exact hT1 _ (by show 48 + i < 56; omega),
              fun b hb' hs ↦ by
                rw [hgb] at hb'
                refine hblT b ?_ hb'
                unfold startBlocks at hs
                rw [f27, f28, f29, ← hprog1.2.2] at hs
                have hs' : b ∈ bl ++ wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat := hs
                rwa [hWB] at hs'⟩))
      unfold StartRes
      rw [hcons]
      have h52 : (g 52).toNat = ((Sym.var 52).eval (h694.envAt c.k g s.data)).toNat := rfl
      refine ⟨by rw [hf0]; exact hne, p', bl, hperm, hprog1, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, ?_⟩
      · rw [f28]; exact hwv1.1
      · rw [f29]; exact hwv1.2.1
      · rw [f29, f27]; exact hwv1.2.2.1
      · rw [f27]; exact hwv1.2.2.2.1
      · rw [f28, f29]; exact hwv1.2.2.2.2
      · rw [f30]
        show (Env.base _ 3 + BitVec.ofInt 64 0).toNat = _
        have hb3 : (h694.envAt c.k g s.data).base 3 = c.outp :=
          Env.base_eq (base3 (rs_get hrs (by decide)) hA.fixed s.data _)
        rw [hb3]
        simp
      · rw [← inW_pi c hj, ← hpi j hj]
        interval_cases j
        · exact hword 31 (.var 101) (by decide +kernel) (by omega)
        · exact hword 32 (.var 102) (by decide +kernel) (by omega)
        · exact hword 33 (.var 103) (by decide +kernel) (by omega)
        · exact hword 34 (.var 104) (by decide +kernel) (by omega)
        · exact hword 35 (.var 105) (by decide +kernel) (by omega)
        · exact hword 36 (.var 106) (by decide +kernel) (by omega)
      · rw [f27, f28, f29]
        show Owned c.σ₀ c.m0 σ' (bl ++ wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)
        rw [hWB]
        exact ⟨ht1.1, fun b hb' ↦ let ⟨hl, hfrb, _, hpos⟩ := ht1.2 b hb'; ⟨hpos, hl, hfrb⟩⟩

end

/-! ## Phase H -/

section
variable [Host] {c : SC}

/-- **Phase H**: from `tail` to the run's end. What `Program::new`'s precondition reads of the entry is
`SHyp.tail`. -/
theorem tailWalk (h : SHyp c) (hp : Placed code c.k) (C : StartCalleesCore c.rt c.S c.H) :
    TailWalk c :=
  tailWalk_of h hp C h.tail.1 (h669_final h hp (hPN_final h hp C (h694_final h hp C)))

end


end

#guard_axioms tailWalk

end ProverX64V3Clmul.Shim.StartK
