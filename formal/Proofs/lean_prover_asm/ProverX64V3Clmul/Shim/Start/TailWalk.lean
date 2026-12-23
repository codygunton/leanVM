module

public import ProverX64V3Clmul.Shim.Start.Err
public import ProverX64V3Clmul.Shim.Start.Eval
public import ProverX64V3Clmul.Shim.Start.HintFrames
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s phase H: the cuts and walks from `tail` to the return

From `tail` (543): the counts left not both `0` (a failure, status `BAD_INPUT`) to `errWit`; `main`'s
frame not a `u32` (`BAD_INPUT`) through the hint map's drop (`h557`), the instructions' buffer's
`free` (`h561`) and the witness's drop (`h564`) to `errNames`; else to `h649`, past the checks, before
`Program::new` (`P649`). `tailWalk` proves `TailWalk` given the end from `h649`.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Shim (Leads restH programNew badInput u32Of fail start Header)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section


def h557 : Cut2 := mk 557 [(.rbx, .var 33), (.r15, .var 34)] (namesW ++ witW) (ret := 561)
def h561 : Cut2 := mk 561 [] (namesW ++ witW) (ret := 564)
def h564 : Cut2 := mk 564 [] namesW
def copyW : List Write :=
  [slotW 832 (.var 44), slotW 840 (.var 45), slotW 848 (.var 46), slotW 856 (.var 47),
    slotW 864 (.var 48), slotW 872 (.var 49), slotW 400 (.var 52), slotW 408 (.var 53),
    slotW 416 (.var 54), slotW 208 (.var 101), slotW 216 (.var 102), slotW 224 (.var 103),
    slotW 232 (.var 104), slotW 64 (.var 105), slotW 72 (.var 106)]
def alignB : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 72 16, alignFactAt 0 408 16]
def h649 : Cut2 :=
  mk 649 [(.rbx, .var 33), (.r15, .var 34), (.r14, .var 100)] (namesW ++ opsW ++ mapW ++ witW)
    (bounds := alignB) (ret := 669)
def h669 : Cut2 :=
  mk 669 [(.rbx, .var 33), (.r15, .var 34), (.r12, .var 35), (.r14, .var 100)]
    (opsW ++ mapW ++ witW ++ copyW) (bounds := alignB) (ret := 694)
def h694 : Cut2 :=
  mk 694 [] [slotW 16 (.var 52), slotW 24 (.var 53), slotW 32 (.var 54), slotW 208 (.var 101),
    slotW 216 (.var 102), slotW 224 (.var 103), slotW 232 (.var 104), slotW 64 (.var 105),
    slotW 72 (.var 106)] (bounds := alignB) (ret := 743)
def h743 : Cut2 := mk 743 [] [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨1, 8, 4, .lit 2⟩]
def cutsH : List Nat := [193, 543, 557, 561, 564, 645, 649, 669, 694, 743]
sym_walk wTail := run code jt cutsH tail.i tail.S
sym_walk wH557 := run code jt cutsH h557.i h557.S
sym_walk wH561 := run code jt cutsH h561.i h561.S
sym_walk wH564 := run code jt cutsH h564.i h564.S
sym_walk wH649 := run code jt cutsH h649.i h649.S
sym_walk wH669 := run code jt cutsH h669.i h669.S
sym_walk wH694 := run code jt cutsH h694.i h694.S
sym_walk wH743 := run code jt cutsH h743.i h743.S


/-! ## The model past the checks -/

/-- **`restH` past the counts' and `main`'s frame's checks**: `Program::new`, then the program. -/
def restPN (hd : Header) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (mf : Nat) : ProverAsm.Model.Shim.Dec ProverAsm.Model.Shim.Program :=
  programNew prog >>= fun stacked ↦ pure ⟨⟨prog, byPc, mf, w,
    (ProverAsm.Model.Shim.eOf (hd.publicInput.take 3), ProverAsm.Model.Shim.eOf (hd.publicInput.drop 3))⟩,
    stacked⟩

/-- The counts left not both `0`: `BAD_INPUT`. -/
theorem restH_counts {hd : Header} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} {es : List Nat} {vs : List (List Nat)}
    (h : es ≠ [] ∨ vs ≠ []) : restH hd prog byPc (w, es, vs) = fail badInput := by
  unfold restH
  split
  · rfl
  · next hc => exact absurd h hc

/-- `main`'s frame not a `u32`: `BAD_INPUT`. -/
theorem restH_frame {hd : Header} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} (h : ¬ hd.mainFrame < 2 ^ 32) :
    restH hd prog byPc (w, [], []) = fail badInput := by
  unfold restH u32Of
  split <;> first | rfl | (exfalso; omega)

/-- Past the checks: `restPN`. -/
theorem restH_pn {hd : Header} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} (h : hd.mainFrame < 2 ^ 32) :
    restH hd prog byPc (w, [], []) = restPN hd prog byPc w hd.mainFrame := by
  unfold restH u32Of restPN
  split <;> rfl

/-! ## What phase H's cuts hold -/

section
variable [Kraken.Labels]

/-- **The witness's drop's facts** for the blocks `wbl`: the `Vec` at `240(%rsp)` within its
capacities, `wbl` the blocks its drop frees, covering what it reads. -/
def WitOk (c : SC) (d : DataMem) (wbl : List HeapBlock) : Prop :=
  WitnessVecOk d c.witA ∧ wbl.map (·.1) = witnessVecFree d c.witA ∧
    ∀ r ∈ witnessVecReads d c.witA, ∃ b ∈ wbl, Drop.Within r.1 r.2 b.1 b.2

/-- **After the hint map's drop** (`BAD_INPUT`, `main`'s frame): the names', the instructions' and
the witness's blocks `start`'s. -/
def P557 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (wbl : List HeapBlock), Leads (start c.hd c.ct) o (fail badInput) ∧
    SBase c (nameOpBlocks g ++ wbl) d ∧ WitOk c d.dmem wbl

/-- **After the instructions' buffer's `free`**: the names' and the witness's blocks. -/
def P561 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (wbl : List HeapBlock), Leads (start c.hd c.ct) o (fail badInput) ∧
    SBase c (vecBlock 16 (g 30).toNat (g 31).toNat ++ wbl) d ∧ WitOk c d.dmem wbl

/-- **After the witness's drop**: the names' buffer. -/
def P564 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o : List Bool, Leads (start c.hd c.ct) o (fail badInput) ∧
    SBase c (vecBlock 16 (g 30).toNat (g 31).toNat) d

/-- **Past the checks** (`.LBB19_131`, 649): `start` leads to `restPN`, R14 (ghost `100`) `main`'s
frame, a `u32`; the names', the instructions', the hint map's and the witness's blocks `start`'s;
the instructions, the hint map, the witness, as at `tail`. -/
def P649 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))),
    Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame) ∧
    (g 100).toNat = c.hd.mainFrame ∧ c.hd.mainFrame < 2 ^ 32 ∧
    SBase c (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d ∧
    (g 30).toNat = c.A.names.length ∧ 16 * (g 30).toNat < 2 ^ 63 ∧ OpsVec d.dmem g prog ∧
    MapHolds c d.dmem c.mapA byPc ∧ WitVec d.dmem g w

end

/-! ## Frames -/

section
variable [Host] {c : SC}

omit [Host] in
/-- The witness's drop's facts in memory that agrees on the `Vec` and on the blocks. -/
theorem WitOk.congr [Kraken.Labels] {d d' : DataMem} {wbl : List HeapBlock} (h : WitOk c d wbl)
    (h24 : AgreeAt d d' c.witA 24) (hag : ∀ b ∈ wbl, AgreeAt d d' b.1 b.2)
    (hnw : ∀ b ∈ wbl, NoWrap b.1 b.2) : WitOk c d' wbl := by
  obtain ⟨hok, hfree, hreads⟩ := h
  have hagR : ∀ r ∈ witnessVecReads d c.witA, AgreeAt d d' r.1 r.2 := by
    intro r hr i hi
    obtain ⟨b, hb, hw⟩ := hreads r hr
    have hnwb := hnw b hb
    have hin : InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) := by
      unfold Drop.Within at hw
      unfold NoWrap at hnwb
      rw [inRange_iff hnwb, toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨j, hj, he⟩ := inRange_exists hnwb hin
    rw [he]
    exact hag b hb j hj
  obtain ⟨hF, hR, hOk⟩ := witness_congr h24 hagR hok
  exact ⟨hOk, by rw [hF]; exact hfree, by rw [hR]; exact hreads⟩

omit [Host] in
/-- The witness's drop's facts in memory that agrees everywhere. -/
theorem WitOk.of_same [Kraken.Labels] {d d' : DataMem} {wbl : List HeapBlock} (h : WitOk c d wbl)
    (heq : ∀ a, d'.get? a = d.get? a) : WitOk c d' wbl := by
  obtain ⟨hok, hfree, hreads⟩ := h
  obtain ⟨hF, hR, hOk⟩ := witness_congr (fun _ _ ↦ heq _) (fun _ _ _ _ ↦ heq _) hok
  exact ⟨hOk, by rw [hF]; exact hfree, by rw [hR]; exact hreads⟩

omit [Host] in
theorem fieldOf_same {d d' : DataMem} (heq : ∀ a, d'.get? a = d.get? a) (a : BitVec 64) (k : Nat) :
    fieldOf d' a k = fieldOf d a k :=
  ProverAsm.Runtime.wordOf_congr fun _ _ ↦ heq _

omit [Host] in
/-- The witness `Vec` in memory that agrees everywhere. -/
theorem WitVec.of_same {d d' : DataMem} {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w) (heq : ∀ a, d'.get? a = d.get? a) : WitVec d' g w := by
  obtain ⟨⟨hp0, hpal, hlen, hel⟩, h54, hle, hcap, hsh⟩ := h
  refine ⟨⟨hp0, hpal, hlen, fun i hi ↦
    shimRepr.witnessElem_frame (hel i hi) (fun _ _ ↦ heq _) (fun _ _ _ _ ↦ heq _)⟩, h54, hle, hcap,
    fun i hi ↦ ?_⟩
  rw [fieldOf_same heq, fieldOf_same heq]
  exact hsh i hi

omit [Host] in
/-- The witness's blocks in memory that agrees everywhere. -/
theorem wBlocks_same {d d' : DataMem} (heq : ∀ a, d'.get? a = d.get? a) (p l k : Nat) :
    wBlocks d' p l k = wBlocks d p l k := by
  unfold wBlocks elemsBlocks elemBlocks innerBlocks
  simp only [fieldOf_same heq]

omit [Host] in
/-- **The hint map's blocks and table, the witness's drop's facts**, in memory `d'` that agrees with
`d` on the map's blocks, on `wbl`, and on the frame's bytes of the witness's `Vec` and the map's
table. -/
theorem tailFacts [Kraken.Labels] {d d' : DataMem} {wbl : List HeapBlock}
    (hok : HintsTableOk d c.mapA) (hw : WitOk c d wbl) (hnw : ∀ b ∈ wbl, NoWrap b.1 b.2)
    (hagH : ProverAsm.Model.End.Agree d d' (ProverAsm.Model.End.hintsBlocks d c.mapA))
    (hagW : ∀ b ∈ wbl, AgreeAt d d' b.1 b.2)
    (hfrW : ∀ i, 248 ≤ i → i < 272 → d'.get? (c.base + BitVec.ofNat 64 i) = d.get? (c.base + BitVec.ofNat 64 i))
    (hfrM : ∀ i, 616 ≤ i → i < 648 → d'.get? (c.base + BitVec.ofNat 64 i) = d.get? (c.base + BitVec.ofNat 64 i)) :
    ProverAsm.Model.End.hintsBlocks d' c.mapA = ProverAsm.Model.End.hintsBlocks d c.mapA ∧
      HintsTableOk d' c.mapA ∧ WitOk c d' wbl := by
  obtain ⟨hHB, hok1⟩ := ProverAsm.Model.End.hints_congr hagH (fun _ hx ↦ hx) (map_fields hfrM) hok
  refine ⟨hHB, hok1, WitOk.congr hw (fun i hi ↦ ?_) hagW hnw⟩
  show d'.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i) =
    d.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  exact hfrW _ (by omega) (by omega)

/-- A byte of a leaf's frame write `(0, lo, hi)` is the frame's byte `j`, `lo ≤ j < hi`. -/
theorem inlim_frame (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lo hi : Nat}
    {a : BitVec 64} (ha : InLim (A.env g d ret) [(0, lo, hi)] a) :
    ∃ j, lo ≤ j ∧ j < hi ∧ a = c.base + BitVec.ofNat 64 j := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [List.mem_singleton] at hq
  subst hq
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  rw [base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have := h.rsp
  have hbt := SC.base_toNat h
  simp only at h1 h2
  have hf : fsz = 976 := rfl
  refine ⟨a.toNat - c.base.toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The witness `Vec`'s word `k` at a cut holding it in `240(%rsp)`. -/
theorem witA_field {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {k j : Nat} (hw : slotW (240 + 8 * k) (.var j) ∈ A.words) :
    fieldOf s.data.dmem c.witA k = (g j).toNat := by
  have := frame_word hA0 hA hw
  unfold fieldOf SC.witA
  rw [ProverAsm.Model.End.Repr.addr_add, show slot 240 + 8 * k = slot (240 + 8 * k) by unfold slot; omega]
  exact this

omit [Host] in
theorem ev_or [Kraken.Labels] (env : Env) (a b : Nat) :
    (Sym.bin .or .W64 (.var a) (.var b)).eval env = env.vars a ||| env.vars b := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [Host] in
theorem tail_w320 : ∀ i < 8,
    findWrite 0 (320 + i) wTail.S1.mem = some (.bin .or .W64 (.var 39) (.var 41), i) := by
  decide +kernel

/-- **An alignment bound** of a cut past phase A (`alignFactAt 0 o 16`, offset `o` of the frame
`16`-aligned), RSP `8` modulo `16` at the entry. -/
theorem align_ok (h : SHyp c) (hD : (rspOf c.m0).toNat % 16 = 8) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (env : Env) (henv : env.base 0 = g 17) {o : Nat} (ho : (o + 8) % 16 = 0) (hob : o < fsz) :
    ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hg : g 17 = c.base := by rw [hfx.base_eq]; rfl
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [henv, hg, BitVec.toNat_and]
  show ((c.base + BitVec.ofInt 64 (o : Int)).toNat &&& (BitVec.ofNat 64 (16 - 1)).toNat) < 1
  rw [BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by omega),
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The input struct's 24 words (`InputWith`'s). -/
def inW (c : SC) : List Nat :=
  [c.pI, c.A.instructions.length, c.pH, c.A.hints.length, c.pA, c.A.armSizes.length,
    c.pNB, (nameBytes c.A.names).length, c.pNL, c.A.names.length, c.pS, c.A.streams.length,
    c.pE, c.A.entries.length, c.pV, c.A.values.length, c.x.adv.mainFrame] ++
    publicInputWords c.x.input ++ [c.x.rho]

/-- **The input's word `i`** at a cut past phase A (`SBase`). -/
theorem inp_word8 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) {i off : Nat} (hi : i < (inW c).length) (hi24 : i < 24) (hoff : off = 8 * i) :
    ((A.env g d ret).load 2 off 8).toNat = (inW c).getD i 0 := by
  subst hoff
  have hb2 : (A.env g d ret).base 2 = c.inp := by
    refine Env.base_eq (n := 192) ?_
    show (A.regions g)[2]? = _
    rw [base_region hrs (by decide)]
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    rw [hfx.regs .rsi]
    rfl
  have hw := natAt_wordOf (h.input.2.1.2 i hi)
  rw [at'] at hw
  rw [load8, hb2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
  show wordOf d.dmem (c.inp + BitVec.ofNat 64 (8 * i)) 8 = _
  rw [List.getD_eq_getElem _ _ hi, show wordOf d.dmem (c.inp + BitVec.ofNat 64 (8 * i)) 8 =
      wordOf c.m0.dmem (c.inp + BitVec.ofNat 64 (8 * i)) 8 from
    wordOf_congr fun t ht ↦ by
      rw [addr_add]
      obtain ⟨hR, hm⟩ := inp_R h (i := 8 * i + t) (by omega)
      exact hb.2.2.1 _ hR hm]
  exact hw

omit [Host] in
theorem inW_length (c : SC) : (inW c).length = 24 := by
  simp [inW, publicInputWords, limbWords]

/-- **`main`'s frame**, the input's word `16`, at a cut past phase A (`SBase`). -/
theorem mainFrame_word (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) : ((A.env g d ret).load 2 128 8).toNat = c.hd.mainFrame :=
  (inp_word8 h hrs hfx hb ret (i := 16) (by rw [inW_length]; decide) (by decide) rfl).trans rfl

/-! ## The walks -/

/-- **The witness's drop**, then `errNames`. -/
theorem h564_final (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S) :
    Ends c h564 (P564 c) := by
  intro g s hA
  obtain ⟨o, hlead, hb⟩ := hA.p
  have hrs : h564.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wH564 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact errNames_final h hp hfree _ s1 (edge_step h hrs hA hb hm hpc (B := errNames)
    (P' := PErrNames c) (σs := [(29, .lit 1)]) (p := 6) (lim := []) (by decide +kernel) rfl
    (by decide +kernel) (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 _ ↦ ⟨o, 1, hlead, rfl, by decide, hb1⟩)

/-- **After the instructions' buffer's `free`**: the witness dropped, then `h564`. -/
theorem h561_final (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb) :
    Ends c h561 (P561 c) := by
  intro g s hA
  obtain ⟨o, wbl, hlead, hb, hwok, hwfree, hwreads⟩ := hA.p
  have hrs : h561.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wH561 ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : h561.rs[0]? = some (17, fsz + 8) := rfl
  have hrdi : reg s1.data .rdi = c.witA := leaf_ptr0 hA0 hA.fixed hm (o := 248) (by decide +kernel)
  have hnd : (vecBlock 16 (g 30).toNat (g 31).toNat ++ wbl).Nodup :=
    let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := h564) rfl (lim := [(0, 0, 8)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := wbl)
    (todo' := vecBlock 16 (g 30).toNat (g 31).toNat)
    (fun b hb ↦ List.mem_append_right _ hb) (hnd.sublist (List.sublist_append_left _ _))
    (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦ List.disjoint_of_nodup_append hnd hb hb'⟩)
    (fun σ ↦ C.witnessVecDrop σ wbl)
    (fun σ hn ht hpre hdf hk hrsp hsame ↦ witDrop_pc h hrs hA (fun b hb ↦ List.mem_append_right _ hb)
      (hnd.sublist (List.sublist_append_right _ _)) hwok hwfree hwreads (by decide +kernel)
      (fun i h1 h2 ↦ frame_not_ret h hrs hA.fixed (by omega) (Nat.lt_of_lt_of_le h2 (by decide)))
      hrdi σ hn ht hpre hdf hk hrsp hsame)
    fun s2 hb2 _ _ ↦ ⟨o, hlead, hb2⟩).bind fun s2 h2 ↦ h564_final h hp C.free _ s2 h2

/-- **After the hint map's drop**: the instructions' buffer freed, then `h561`. -/
theorem h557_final (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb) :
    Ends c h557 (P557 c) := by
  intro g s hA
  obtain ⟨o, wbl, hlead, hb, hwit⟩ := hA.p
  have hrs : h557.rs.take 6 = baseRs := rfl
  have hnw : ∀ b ∈ wbl, NoWrap b.1 b.2 := fun b hb' ↦
    let ⟨_, hn0, ht0, _⟩ := hb.2.1; (hn0.2.1.2.2 b (ht0.2 b (List.mem_append_right _ hb')).1).2.1
  refine At2.walk hp hA wH557 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0)).eval
        (h557.envAt c.k g s.data) = true := hc.1
    rw [ev_eq0] at hc1
    have h33 : g 33 = 0#64 := of_decide_eq_true hc1
    unfold nameOpBlocks at hb
    rw [vecBlock_zero (size := 48) h33, List.append_nil] at hb
    exact h561_final h hp C _ s1 (edge_step h hrs hA hb hm hpc (B := h561) (P' := P561 c) (σs := [])
      (p := 6) (lim := []) (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide +kernel))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hb1 hsame ↦ ⟨o, wbl, hlead, hb1, WitOk.of_same hwit fun a ↦ hsame a not_inLim_nil⟩)
  · have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0)).eval
        (h557.envAt c.k g s.data) = false := hc.1
    rw [ev_eq0] at hc1
    have h33 : g 33 ≠ 0#64 := of_decide_eq_false hc1
    unfold nameOpBlocks at hb
    rw [vecBlock_ne (size := 48) h33] at hb
    have hrdi : reg s1.data .rdi = g 34 := hm.regs .rdi (.var 34) (by decide +kernel)
    have hnd : ((vecBlock 16 (g 30).toNat (g 31).toNat ++ [(g 34, 48 * (g 33).toNat)]) ++ wbl).Nodup :=
      let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
    refine (give_call h hrs rfl rfl hA hb hm hpc (B := h561) rfl (lim := [(0, 0, 8)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := [(g 34, 48 * (g 33).toNat)])
      (todo' := vecBlock 16 (g 30).toNat (g 31).toNat ++ wbl)
      (fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb))
      (hnd.sublist (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)))
      (fun b hb' ↦ by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact ⟨List.mem_append_left _ (List.mem_append_left _ hb'), fun hx ↦
            List.disjoint_of_nodup_append (List.Nodup.of_append_left hnd) hb' hx⟩
        · exact ⟨List.mem_append_right _ hb', fun hx ↦
            List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx) hb'⟩)
      (C.free · _)
      (fun σ hn ht hpre hdf _ _ _ ↦ free_gives hn ht hpre hdf
        (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) hrdi)
      fun s2 hb2 hkeep hheld ↦ ⟨o, wbl, hlead, hb2, WitOk.congr hwit (fun i hi ↦ ?_)
        (fun b hb' i hi ↦ hkeep b (List.mem_append_right _ hb')
          (fun hx ↦ List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx) hb') i hi) hnw⟩).bind
      fun s2 h2 ↦ h561_final h hp C _ s2 h2
    have := h.rsp
    have hbt := SC.base_toNat h
    have hf : fsz = 976 := rfl
    show s2.data.dmem.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hheld _ (held_frame h (by omega)) (frame_not_ret h hrs hA.fixed (by omega) (by omega))

/-- **Phase H's start**: the counts' and `main`'s frame's checks; a failure to `errWit` or, through
the hint map's drop, `h557`; else `h649`, from which the end is given. -/
theorem tail_final (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb)
    (hD : (rspOf c.m0).toNat % 16 = 8) (hPN : Ends c h649 (P649 c)) : Ends c tail (PTail c) := by
  intro g s hA
  obtain ⟨o, prog, byPc, w, es, vs, hlead, hb, h30, h30lt, hops, hmap, hwv, h39, h41⟩ := hA.p
  have hrs : tail.rs.take 6 = baseRs := rfl
  have hA0 : tail.rs[0]? = some (17, fsz + 8) := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  -- The witness's drop's facts at `tail`.
  have hf0 : fieldOf s.data.dmem c.witA 0 = (g 52).toNat := witA_field hA0 hA (k := 0) (by decide +kernel)
  have hf1 : fieldOf s.data.dmem c.witA 1 = (g 53).toNat := witA_field hA0 hA (k := 1) (by decide +kernel)
  have hf2 : fieldOf s.data.dmem c.witA 2 = (g 54).toNat := witA_field hA0 hA (k := 2) (by decide +kernel)
  have hwok : WitnessVecOk s.data.dmem c.witA :=
    witnessVecOk_of (by rw [hf2, hf0]; exact hwv.2.2.1) (by rw [hf1, hf2]; exact hwv.2.2.2.2)
  have hwbl : wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat =
      wBlocks s.data.dmem (fieldOf s.data.dmem c.witA 1) (fieldOf s.data.dmem c.witA 2)
        (fieldOf s.data.dmem c.witA 0) := by rw [hf0, hf1, hf2]
  have hwit : WitOk c s.data.dmem (wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) :=
    ⟨hwok, by rw [hwbl, wBlocks_free], fun r hr ↦ by rw [hwbl]; exact wBlocks_reads hwok r hr⟩
  have hok : HintsTableOk s.data.dmem c.mapA := let ⟨_, _, _, _, _, hok, _⟩ := hmap; hok
  -- The blocks `start` owns: fresh, not wrapping around.
  have hfr : ∀ b ∈ nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, ∀ i < b.2,
      c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦
    let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi
  have hnw : ∀ b ∈ nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, NoWrap b.1 b.2 := fun b hb' ↦
    let ⟨_, hn0, ht0, _⟩ := hb.2.1; (hn0.2.1.2.2 b (ht0.2 b hb').1).2.1
  have hmemH : ∀ {b}, b ∈ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA →
      b ∈ nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat :=
    fun hb' ↦ List.mem_append_left _ (List.mem_append_right _ hb')
  have hmemW : ∀ {b}, b ∈ wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat →
      b ∈ nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat :=
    fun hb' ↦ List.mem_append_right _ hb'
  -- The counts' check: `orq` of the two counts left.
  have hcnt : (g 39 ||| g 41 = 0#64) → es = [] ∧ vs = [] := fun h0 ↦ by
    rw [BitVec.or_eq_zero_iff] at h0
    rw [h0.1] at h39
    rw [h0.2] at h41
    exact ⟨List.eq_nil_of_length_eq_zero h39.symm, List.eq_nil_of_length_eq_zero h41.symm⟩
  have hmf : ((Sym.load 2 128 8).eval (tail.envAt c.k g s.data)).toNat = c.hd.mainFrame := by
    exact mainFrame_word h hrs hA.fixed hb _
  refine At2.walk hp hA wTail ⟨trivial, trivial, rfl, trivial⟩ ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The counts not both `0`: `errWit` with `BAD_INPUT`.
    have hc1 : (SBool.not (SBool.cmp .eq .W64 (.bin .or .W64 (.var 39) (.var 41)) (.lit 0))).eval
        (tail.envAt c.k g s.data) = true := hc.1
    rw [ev_not, ev_eqlit0, ev_or] at hc1
    have hor : g 39 ||| g 41 ≠ 0#64 := fun h0 ↦ by simp [show (tail.envAt c.k g s.data).vars = g from rfl, h0] at hc1
    have hev : es ≠ [] ∨ vs ≠ [] := by
      cases es with
      | cons _ _ => exact .inl (List.cons_ne_nil _ _)
      | nil => cases vs with
        | cons _ _ => exact .inr (List.cons_ne_nil _ _)
        | nil =>
          refine absurd ?_ hor
          have e39 : g 39 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h39)
          have e41 : g 41 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h41)
          rw [e39, e41]
          rfl
    rw [restH_counts hev] at hlead
    refine errWit_final h hp C _ s1 (edge_step h hrs hA hb hm hpc (B := errWit) (P' := PErrWit c)
      (σs := [(29, .lit 1)]) (p := 6) (lim := [(0, 320, 328)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
    obtain ⟨hHB, hok1, hwit1⟩ := tailFacts hok hwit (fun b hb' ↦ hnw b (hmemW hb'))
      (fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel) (hfr b (hmemH hb') i hi)))
      (fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel) (hfr b (hmemW hb') i hi)))
      (fun i h1 h2 ↦ hsame _ (frame_not_in h hrs hA.fixed (by omega) fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr (by change i < 320; omega)⟩))
      (fun i h1 h2 ↦ hsame _ (frame_not_in h hrs hA.fixed (by omega) fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl (by change 328 ≤ i; omega)⟩))
    exact ⟨o, 1, _, hlead, rfl, by decide, by rw [hHB]; exact hb1, hok1, hwit1⟩
  · -- Past the checks: `h649`, memory as at `tail` (the `orq` writes `0` over `0`).
    have hc1 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 2 128 8) (.lit 32)) (.lit 0)).eval
        (tail.envAt c.k g s.data) = true := hc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 (.bin .or .W64 (.var 39) (.var 41)) (.lit 0))).eval
        (tail.envAt c.k g s.data) = false := hc.2.1
    rw [ev_shr32, hmf] at hc1
    rw [ev_not, ev_eqlit0, ev_or] at hc2
    have hor : g 39 ||| g 41 = 0#64 := by
      simpa [show (tail.envAt c.k g s.data).vars = g from rfl] using hc2
    obtain ⟨rfl, rfl⟩ := hcnt hor
    have hlt : c.hd.mainFrame < 2 ^ 32 := of_decide_eq_true hc1
    rw [restH_pn hlt] at hlead
    refine hPN _ s1 (edge_step h hrs hA hb hm hpc (B := h649) (P' := P649 c)
      (σs := [(100, .load 2 128 8)]) (p := 6) (lim := [(0, 320, 328)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fresh2_none (by decide +kernel))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun q hq ↦ ?_) fun hb1 hsame ↦ ?_)
    · have henv : (h649.envAt c.k (gOf [(100, .load 2 128 8)] (tail.envAt c.k g s.data)) s1.data).base 0 =
          g 17 := Env.base_eq (n := fsz + 8) (by show (h649.regions _)[0]? = _; rw [Cut.regions_get]; rfl)
      change q ∈ alignB at hq
      simp only [alignB, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact align_ok h hD hA.fixed _ henv (by decide) (by decide)
    have h39z : g 39 = 0#64 := (BitVec.or_eq_zero_iff.mp hor).1
    have heq : ∀ a, s1.data.dmem.get? a = s.data.dmem.get? a := by
      intro a
      by_cases hl : InLim (tail.envAt c.k g s.data) [(0, 320, 328)] a
      · obtain ⟨j, hj1, hj2, rfl⟩ := inlim_frame h hrs hA.fixed hl
        obtain ⟨i, hi, rfl⟩ : ∃ i < 8, j = 320 + i := ⟨j - 320, by omega, by omega⟩
        have h1 : s1.data.dmem.get? (c.base + BitVec.ofNat 64 (320 + i)) =
            memByte (tail.envAt c.k g s.data) wTail.S1.mem 0 c.base (320 + i) :=
          hm.mem 0 _ _ (base0 hA0 hA.fixed s.data _) _ (by omega)
        have hk := hA.m.known (slotW 312 (.var 39)) (by decide +kernel) i hi
        have hb0 : (tail.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
        simp only [slotW, slot] at hk
        rw [hb0] at hk
        rw [h1, memByte, tail_w320 i hi]
        dsimp only
        rw [ev_or]
        show some (byteOf (g 39 ||| g 41) i) = _
        rw [hor, ← h39z]
        exact hk.symm
      · exact hsame a hl
    obtain ⟨hmap1, hHB⟩ := MapHolds.frame hmap (fun _ _ ↦ heq _) (fun _ _ _ ↦ heq _) (fun _ _ _ _ ↦ heq _)
    refine ⟨o, prog, byPc, w, hlead, ?_, hlt, ?_, h30, h30lt, OpsVec.frame hops fun _ _ _ ↦ heq _,
      hmap1, WitVec.of_same hwv heq⟩
    · show ((Sym.load 2 128 8).eval (tail.envAt c.k g s.data)).toNat = _
      exact hmf
    · rw [hHB, wBlocks_same heq]
      exact hb1
  · -- `main`'s frame not a `u32`: the hint map dropped, `h557` with `BAD_INPUT`.
    have hc1 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 2 128 8) (.lit 32)) (.lit 0)).eval
        (tail.envAt c.k g s.data) = false := hc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 (.bin .or .W64 (.var 39) (.var 41)) (.lit 0))).eval
        (tail.envAt c.k g s.data) = false := hc.2.1
    rw [ev_shr32, hmf] at hc1
    rw [ev_not, ev_eqlit0, ev_or] at hc2
    have hor : g 39 ||| g 41 = 0#64 := by
      simpa [show (tail.envAt c.k g s.data).vars = g from rfl] using hc2
    obtain ⟨rfl, rfl⟩ := hcnt hor
    rw [restH_frame (of_decide_eq_false hc1)] at hlead
    have hrdi : reg s1.data .rdi = c.mapA := leaf_ptr0 hA0 hA.fixed hm (o := 616) (by decide +kernel)
    have hnd : (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat).Nodup :=
      let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
    have hlim2 : ∀ i, 248 ≤ i → i < 648 → (i < 320 ∨ 328 ≤ i) → ∀ q ∈ [(0, 0, 8), (0, 320, 328)],
        q.1 = 0 ∧ (q.2.2 ≤ i ∨ i < q.2.1) := fun i h1 _ h3 q hq ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨rfl, .inl (by simp only; omega)⟩
      · rcases h3 with h3 | h3
        · exact ⟨rfl, .inr h3⟩
        · exact ⟨rfl, .inl h3⟩
    refine (give_call h hrs rfl rfl hA hb hm hpc (B := h557) rfl (lim := [(0, 0, 8), (0, 320, 328)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (G := ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
      (todo' := nameOpBlocks g ++ wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)
      (fun b hb' ↦ hmemH hb')
      (hnd.sublist (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)))
      (fun b hb' ↦ by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact ⟨List.mem_append_left _ (List.mem_append_left _ hb'), fun hx ↦
            List.disjoint_of_nodup_append (List.Nodup.of_append_left hnd) hb' hx⟩
        · exact ⟨List.mem_append_right _ hb', fun hx ↦
            List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx) hb'⟩)
      (fun σ ↦ C.hintsDrop c.mapA (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) σ)
      (fun σ hn ht hpre hdf hk hrsp hsame ↦ hintsDrop_pc h C hrs rfl hA (fun b hb' ↦ hmemH hb')
        (hnd.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))) hok
        (by decide +kernel) (fun i h1 h2 ↦ frame_not_in h hrs hA.fixed (by omega)
          (hlim2 i (by omega) (by omega) (.inr (by omega)))) hrdi σ hn ht hpre hdf hk hrsp hsame)
      fun s2 hb2 hkeep hheld ↦ ⟨o, _, hlead, hb2, WitOk.congr hwit (fun i hi ↦ ?_)
        (fun b hb' i hi ↦ hkeep b (hmemW hb')
          (fun hx ↦ List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx) hb') i hi)
        (fun b hb' ↦ hnw b (hmemW hb'))⟩).bind fun s2 h2 ↦ h557_final h hp C _ s2 h2
    show s2.data.dmem.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 248 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hheld _ (held_frame h (by omega)) (frame_not_in h hrs hA.fixed (by omega)
      (hlim2 _ (by omega) (by omega) (.inl (by omega))))

/-! ## Past the checks: the names' buffer freed (649 to 669) -/

section
variable [Kraken.Labels]

/-- **The hint map at `a` holds `byPc`**, as `Program::new` reads it: `MapHolds` unless the table is
the empty singleton (`mask` `0`), whose entries are none. -/
def MapOk (c : SC) (d : DataMem) (a : BitVec 64) (byPc : List (Nat × List RHint)) : Prop :=
  (fieldOf d a 1 ≠ 0 → MapHolds c d a byPc) ∧ (fieldOf d a 1 = 0 → byPc = [] ∧ fieldOf d a 3 = 0)

/-- **Before `Program::new`** (`.LBB19_133`, 669): `start` leads to `restPN`; RBX, R15, R12 the
instructions' `Vec` (ghosts `33` to `35`), R14 `main`'s frame (ghost `100`, a `u32`); the
instructions', the hint map's and the witness's blocks `start`'s; the instructions, the hint map
(`MapOk`), the witness; ghosts `101` to `106` the public input's six words (the input's words `17`
to `22`). -/
def P669 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))),
    Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame) ∧
    (g 100).toNat = c.hd.mainFrame ∧ c.hd.mainFrame < 2 ^ 32 ∧
    SBase c (vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d ∧
    OpsVec d.dmem g prog ∧ MapOk c d.dmem c.mapA byPc ∧ WitVec d.dmem g w ∧
    ∀ j < 6, (g (101 + j)).toNat = (inW c).getD (17 + j) 0

end

omit [Host] in
theorem MapOk.of_holds [Kraken.Labels] {d : DataMem} {a : BitVec 64} {byPc : List (Nat × List RHint)}
    (h : MapHolds c d a byPc) : MapOk c d a byPc := by
  refine ⟨fun _ ↦ h, fun hm ↦ ?_⟩
  obtain ⟨ctrl, t, mp, hraw, hrep, hok, hitems, -⟩ := h
  have hc1 : fieldOf d a 1 = t.mask := hraw.mask.2
  have hc3 : fieldOf d a 3 = t.items := hraw.items.2
  have h0 := (hrep.empty (hc1 ▸ hm)).1
  refine ⟨List.eq_nil_of_length_eq_zero (by omega), by omega⟩

omit [Host] in
/-- The hint map (`MapOk`) and its blocks in memory that agrees on its 48 bytes and its blocks. -/
theorem MapOk.frame [Kraken.Labels] {d d' : DataMem} {a : BitVec 64} {byPc : List (Nat × List RHint)}
    (h : MapOk c d a byPc) (hhdr : AgreeAt d d' a 48)
    (hbl : ProverAsm.Model.End.Agree d d' (ProverAsm.Model.End.hintsBlocks d a))
    (hok : HintsTableOk d a) :
    MapOk c d' a byPc ∧ ProverAsm.Model.End.hintsBlocks d' a = ProverAsm.Model.End.hintsBlocks d a := by
  have hf : ∀ k, 8 * k + 8 ≤ 48 → fieldOf d' a k = fieldOf d a k := fun k hk ↦ hhdr.field hk
  obtain ⟨hHB, -⟩ := ProverAsm.Model.End.hints_congr hbl (fun _ hx ↦ hx) (fun k hk ↦ hf k (by omega)) hok
  refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, hHB⟩
  · rw [hf 1 (by omega)] at hm
    exact (MapHolds.frame (h.1 hm) hhdr (fun h0 ↦ absurd h0 hm) hbl).1
  · rw [hf 1 (by omega)] at hm
    rw [hf 3 (by omega)]
    exact h.2 hm

omit [Host] in
/-- **The witness `Vec`** and its blocks in memory that agrees on its blocks. -/
theorem WitVec.frame {d d' : DataMem} {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w)
    (hag : ∀ b ∈ wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat, AgreeAt d d' b.1 b.2) :
    WitVec d' g w ∧ wBlocks d' (g 53).toNat (g 54).toNat (g 52).toNat =
      wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat := by
  obtain ⟨⟨hp0, hpal, hlen, hel⟩, h54, hle, hcap, hsh⟩ := h
  have helem : ∀ j < (g 54).toNat, AgreeAt d d' (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) 48 := by
    intro j hj
    have hk : (g 52).toNat ≠ 0 := by omega
    have hmem : (BitVec.ofNat 64 (g 53).toNat, 48 * (g 52).toNat) ∈
        wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat := by
      unfold wBlocks
      exact List.mem_append_right _ (by simp [vecBlock, hk])
    exact (hag _ hmem).shift (by omega)
  have hblk : ∀ j < (g 54).toNat, ∀ b ∈ elemBlocks d (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)),
      AgreeAt d d' b.1 b.2 := fun j hj b hb ↦ hag b (by
    unfold wBlocks elemsBlocks
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, hb⟩))
  have haddr : ∀ j, BitVec.ofNat 64 ((g 53).toNat + 48 * j) =
      BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j) := fun j ↦ BitVec.ofNat_add _ _
  have hcongr : ∀ j < (g 54).toNat, elemBlocks d' (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) =
      elemBlocks d (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) := by
    intro j hj
    have hx := hel j (by omega)
    rw [haddr] at hx
    refine ProverAsm.Model.End.Repr.elemBlocks_congr hx fun b hb i hi ↦ ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact helem j hj i hi
    · exact hblk j hj b hb i hi
  refine ⟨⟨⟨hp0, hpal, hlen, fun i hi ↦ ?_⟩, h54, hle, hcap, fun i hi ↦ ?_⟩, ?_⟩
  · have hx := hel i hi
    rw [haddr] at hx ⊢
    exact shimRepr.witnessElem_frame hx (helem i (by omega)) (hblk i (by omega))
  · rw [(helem i hi).field (by omega), (helem i hi).field (by omega)]
    exact hsh i hi
  · unfold wBlocks elemsBlocks
    congr 1
    refine List.flatMap_congr fun j hj ↦ ?_
    exact hcongr j (by have := List.mem_range'.mp hj; omega)

omit [Host] in
theorem vecBlock_mem {size : Nat} {cap ptr : BitVec 64} (h : cap.toNat ≠ 0) :
    (BitVec.ofNat 64 ptr.toNat, size * cap.toNat) ∈ vecBlock size cap.toNat ptr.toNat := by
  simp [vecBlock, h]

/-- The public input's words at 669: the input's words `17` to `22`, copied to ghosts `101` to `106`. -/
theorem pi_words (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) :
    ∀ j < 6, ((A.env g d ret).load 2 (136 + 8 * j) 8).toNat = (inW c).getD (17 + j) 0 := by
  intro j hj
  exact inp_word8 h hrs hfx hb ret (i := 17 + j) (by rw [inW_length]; omega) (by omega) (by omega)

/-- The ghosts past 649: the public input's six words. -/
def sgPI : List (Nat × Sym) :=
  [(101, .load 2 136 8), (102, .load 2 144 8), (103, .load 2 152 8), (104, .load 2 160 8),
    (105, .load 2 168 8), (106, .load 2 176 8)]

/-- The frame bytes the copies before `Program::new` write (`208`, `64`, `400`, `832(%rsp)`). -/
def limC : List (Nat × Nat × Nat) := [(0, 72, 88), (0, 216, 248), (0, 408, 432), (0, 840, 888)]

/-- **From 649**: the names' buffer freed (or none), the copies, to 669. -/
theorem h649_final (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S)
    (hD : (rspOf c.m0).toNat % 16 = 8) (hN : Ends c h669 (P669 c)) : Ends c h649 (P649 c) := by
  intro g s hA
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, hb, h30, h30lt, hops, hmap, hwv⟩ := hA.p
  have hrs : h649.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hmapOk := MapOk.of_holds hmap
  have hok : HintsTableOk s.data.dmem c.mapA := let ⟨_, _, _, _, _, hok, _⟩ := hmap; hok
  have hgen : ∀ d' : DataMem,
      (∀ i, 616 ≤ i → i < 664 → d'.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) →
      (∀ b ∈ vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, AgreeAt s.data.dmem d' b.1 b.2) →
      OpsVec d' g prog ∧
      (MapOk c d' c.mapA byPc ∧ ProverAsm.Model.End.hintsBlocks d' c.mapA =
        ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) ∧
      (WitVec d' g w ∧ wBlocks d' (g 53).toNat (g 54).toNat (g 52).toNat =
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) := by
    intro d' hhdr hag
    refine ⟨OpsVec.frame hops fun h0 ↦ hag _ (List.mem_append_left _ (List.mem_append_left _ (vecBlock_mem h0))),
      MapOk.frame hmapOk (fun i hi ↦ ?_) (fun b hb' ↦ hag b (List.mem_append_left _ (List.mem_append_right _ hb')))
        hok,
      WitVec.frame hwv fun b hb' ↦ hag b (List.mem_append_right _ hb')⟩
    show d'.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hhdr _ (by omega) (by omega)
  have hlimF : ∀ i, 616 ≤ i → i < 664 → ∀ q ∈ (0, 0, 8) :: limC, q.1 = 0 ∧ (q.2.2 ≤ i ∨ i < q.2.1) := by
    intro i h1 h2 q hq
    simp only [limC, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp only; omega⟩
  have hsg : ∀ j < 6, gOf sgPI (h649.envAt c.k g s.data) (101 + j) =
      (Sym.load 2 (136 + 8 * j) 8).eval (h649.envAt c.k g s.data) := by
    intro j hj
    interval_cases j <;> rfl
  have hpi := pi_words h hrs hA.fixed hb (Host.addrOf (c.k + h649.ret)).toBitVec
  refine At2.walk hp hA wH649 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No names' buffer: to 669.
    have h30z : g 30 = 0#64 := ghost_eq0 hc.1
    unfold nameOpBlocks at hb
    rw [vecBlock_zero h30z, List.nil_append] at hb
    refine hN _ s1 (edge_step h hrs hA hb hm hpc (B := h669) (P' := P669 c) (σs := sgPI) (p := 6)
      (lim := limC) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun q hq ↦ ?_)
      fun hb1 hsame ↦ ?_)
    · have henv : (h669.envAt c.k (gOf sgPI (h649.envAt c.k g s.data)) s1.data).base 0 = g 17 :=
        Env.base_eq (n := fsz + 8) (by show (h669.regions _)[0]? = _; rw [Cut.regions_get]; rfl)
      change q ∈ alignB at hq
      simp only [alignB, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact align_ok h hD hA.fixed _ henv (by decide) (by decide)
    obtain ⟨hops1, ⟨hmap1, hHB⟩, hwv1, hWB⟩ := hgen _
      (fun i h1 h2 ↦ hsame _ (frame_not_in h hrs hA.fixed (by omega) fun q hq ↦
        hlimF i h1 h2 q (List.mem_cons_of_mem _ hq)))
      (fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel)
        (let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi)))
    refine ⟨o, prog, byPc, w, hlead, h100, hlt, ?_, hops1, hmap1, hwv1, fun j hj ↦ ?_⟩
    · show SBase c (vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s1.data.dmem c.mapA ++
        wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) s1.data
      rw [hHB, hWB]
      exact hb1
    · rw [hsg j hj]
      exact hpi j hj
  · -- The names' buffer freed, to 669.
    have h30n : g 30 ≠ 0#64 := ghost_ne0 hc.1
    unfold nameOpBlocks at hb
    rw [vecBlock_ne h30n] at hb
    have hrdi : reg s1.data .rdi = g 31 := hm.regs .rdi (.var 31) (by decide +kernel)
    have hnd : ((g 31, 16 * (g 30).toNat) :: (vecBlock 48 (g 33).toNat (g 34).toNat ++
        ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)).Nodup :=
      let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
    refine (give_call h hrs rfl rfl hA hb hm hpc (B := h669) rfl (lim := (0, 0, 8) :: limC)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := sgPI) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun d q hq ↦ ?_) (G := [(g 31, 16 * (g 30).toNat)])
      (todo' := vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)
      (fun b hb' ↦ by rw [List.mem_singleton] at hb'; subst hb'; exact List.mem_cons_self)
      hnd.of_cons (fun b hb' ↦ ⟨List.mem_cons_of_mem _ hb', fun hx ↦ by
        rw [List.mem_singleton] at hx; subst hx; exact (List.nodup_cons.mp hnd).1 hb'⟩)
      (hfree · _)
      (fun σ hn ht hpre hdf _ _ _ ↦ free_gives hn ht hpre hdf List.mem_cons_self hrdi)
      fun s2 hb2 hkeep hheld ↦ ?_).bind fun s2 h2 ↦ hN _ s2 h2
    · have henv : (h669.envAt c.k (gOf sgPI (h649.envAt c.k g s.data)) d).base 0 = g 17 :=
        Env.base_eq (n := fsz + 8) (by show (h669.regions _)[0]? = _; rw [Cut.regions_get]; rfl)
      change q ∈ alignB at hq
      simp only [alignB, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact align_ok h hD hA.fixed _ henv (by decide) (by decide)
    obtain ⟨hops1, ⟨hmap1, hHB⟩, hwv1, hWB⟩ := hgen _
      (fun i h1 h2 ↦ hheld _ (held_frame h (by omega)) (frame_not_in h hrs hA.fixed (by omega)
        (hlimF i h1 h2)))
      (fun b hb' i hi ↦ hkeep b (List.mem_cons_of_mem _ hb') (fun hx ↦ by
        rw [List.mem_singleton] at hx; subst hx; exact (List.nodup_cons.mp hnd).1 hb') i hi)
    refine ⟨o, prog, byPc, w, hlead, h100, hlt, ?_, hops1, hmap1, hwv1, fun j hj ↦ ?_⟩
    · show SBase c (vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s2.data.dmem c.mapA ++
        wBlocks s2.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) s2.data
      rw [hHB, hWB]
      exact hb2
    · rw [hsg j hj]
      exact hpi j hj

/-- **Phase H**, given the end from `h669` (`Program::new` and the return). -/
theorem tailWalk (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb)
    (hD : (rspOf c.m0).toNat % 16 = 8) (hN : Ends c h669 (P669 c)) : TailWalk c :=
  fun _ ↦ tail_final h hp C hD (h649_final h hp C.free hD hN)

end

end

#guard_axioms tailWalk

end ProverX64V3Clmul.Shim.Start
