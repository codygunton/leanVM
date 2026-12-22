module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Hints.Find.Ends

/-!
# `walk::<Mem>`'s inlined probe of the g-power index (x86-64)

The `Mem`'s `GPow` at `ma + 48` (`MemFullAt.gpow`), its index at `ma + 72`, as the handler's walks
read them from `On`:

- `idxOf`, `Held.co`: the index as `FindProof.Co` reads it (`FindProof.probe_loop` and its facts);
- `On.l80`, `On.l88`, `On.l104`: the slots' pointer, the slot count, the tags' pointer (region `2`);
- `On.tag_env`: a walk at the tag byte of slot `q` (`sTag`, region `5` the byte, read-only);
- `On.slot_env`: a walk at slot `q` (region `5` its 16 bytes, read-only): its key and exponent;
- `find_of_tag_clear`: the tag bit clear, `Index.find` misses.

`Deref`'s prefix (`3470`/`3479`, `4809`/`4818`) and its `Pc`/`Fp` modes (`4899`/`4907`,
`4956`/`4964`) probe the index with these.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr GPowAt IndexAt)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

@[expose] public section

/-- The `Mem`'s index as the probe reads it: `2 ^ e` slots at `slots`, their tags at `tags`. -/
def idxOf (h : GPowHdr) (t : GPow) : ProverX64V3Clmul.Hints.FindProof.Co :=
  ⟨t.index, Nat.log2 t.index.slots.size, h.index.slots, h.index.tags⟩

end

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
theorem ma_add (a b : Nat) : c.ma + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.ma + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The `GPow` in memory. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.gp {d : DataMem} (H : Held c s d) : GPowAt d (c.ma + BitVec.ofNat 64 48) s.hm.gh s.mem.g :=
  H.mem.gpow

/-- The index in memory. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.idx {d : DataMem} (H : Held c s d) :
    IndexAt d (c.ma + BitVec.ofNat 64 72) s.hm.gh.index s.mem.g.index := by
  have := H.gp.2.2.2.1
  rwa [ma_add] at this

section
variable {ex : List Region} {ro : List Nat} {ret : BitVec 64}

/-- The index's slot count. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l88 (h : On c s L m) :
    (c.env m ex ro ret).load 2 88 8 = BitVec.ofNat 64 s.mem.g.index.slots.size := by
  have hw := h.held.idx.1.2.2.1
  exact E3.mem_load (by rw [ma_add] at hw; exact hw)

/-- The index's slots' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l80 (h : On c s L m) : (c.env m ex ro ret).load 2 80 8 = s.hm.gh.index.slots := by
  have hw := h.held.idx.1.2.1
  rw [E3.mem_load (by rw [ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The index's tags' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l104 (h : On c s L m) : (c.env m ex ro ret).load 2 104 8 = s.hm.gh.index.tags := by
  have hw := h.held.idx.2.1.2.1
  rw [E3.mem_load (by rw [ma_add, ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-- **The index as the probe reads it**, from `Held`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.co {d : DataMem} (H : Held c s d) : (idxOf s.hm.gh s.mem.g).At d := by
  have hb : ∀ r ∈ s.hm.gh.blocks s.mem.g, r ∈ s.blocks := fun r hr ↦
    LS.mem_blocks.1 (by simp only [MemHdrs.blocks, List.mem_append]; exact .inr hr)
  have hsl := (H.live _ (hb (s.hm.gh.index.slots, 16 * s.mem.g.index.slots.size)
    (by simp [GPowHdr.blocks, IndexHdr.blocks]))).2.2
  have htg := (H.live _ (hb (s.hm.gh.index.tags, s.mem.g.index.slots.size)
    (by simp [GPowHdr.blocks, IndexHdr.blocks]))).2.2
  exact ProverX64V3Clmul.Hints.FindProof.Co.At.of_indexAt H.idx H.mem.inv.index_wf hsl htg

omit [Host] in
/-- A block of the `GPow` is one of the loop's. -/
theorem gblock {r : Region} (hr : r ∈ s.hm.gh.blocks s.mem.g) : r ∈ s.blocks :=
  LS.mem_blocks.1 (by simp only [MemHdrs.blocks, List.mem_append]; exact .inr hr)

/-- A region of the loop's blocks is apart from the fixed regions. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.block_fixed {d : DataMem} (H : Held c s d)
    {b : Region} (hb : b ∈ s.blocks) : ∀ r ∈ c.fixedRegs, Apart b.1 b.2 r.1 r.2 := by
  intro r hr
  have hp := H.disj.2
  unfold LS.regions at hp
  exact ((List.pairwise_append.mp hp).2.2 r hr b hb).symm

/-- **At the tag byte of slot `q`** (`sTag tR iR rs`, `tR` the tags, `iR` `q`): region `5` the
byte, read-only; the environment is well formed, the machine matches, the byte is the index's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tag_env (h : On c s L m) {tR iR : Reg64}
    {q : Nat} (hq : q < s.mem.g.index.slots.size) (ht : reg m tR = s.hm.gh.index.tags)
    (hi : reg m iR = BitVec.ofNat 64 q) {rs : List (Reg64 × Sym)} (ret : BitVec 64)
    (hrs : ∀ p ∈ rs, m.regs.get64 p.1 =
      p.2.eval (c.env m [(s.hm.gh.index.tags + BitVec.ofNat 64 q, 1)] [5] ret)) :
    let env := c.env m [(s.hm.gh.index.tags + BitVec.ofNat 64 q, 1)] [5] ret
    env.WFRo ∧ Match env (sTag tR iR rs) m ∧
      env.load 5 0 1 = BitVec.ofNat 64 (s.mem.g.index.tags[q]!).toNat := by
  intro env
  have H := h.held
  have hco := H.co
  have hb : (s.hm.gh.index.tags, s.mem.g.index.slots.size) ∈ s.blocks :=
    gblock (by simp [GPowHdr.blocks, IndexHdr.blocks])
  have hl := H.live _ hb
  have hle : q + 1 ≤ s.mem.g.index.slots.size := hq
  have hwf : env.WFRo := by
    refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro he he' ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨E3.sub_mapped hl.2.1 hle, E3.sub_noWrap hl.2.2 hle (Nat.succ_pos _)⟩
    · simp only [List.mem_singleton] at he; subst he
      exact E3.sub_apart hl.2.2 hle (Nat.succ_pos _) (H.block_fixed hb r hr)
    · exfalso
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hne hro
  have hb5 : env.base 5 = s.hm.gh.index.tags + BitVec.ofNat 64 q :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  refine ⟨hwf, h.handler_match (by simp) (by simp) hrs (by simp) (fun p hp ↦ ?_), ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp
    show BinOp.apply .add .W64 (env.regs tR) (env.regs iR) = env.base 5 + BitVec.ofInt 64 0
    rw [show env.regs tR = reg m tR from rfl, show env.regs iR = reg m iR from rfl, ht, hi, hb5,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine ProverX64V3Clmul.Hints.FindProof.load1_of_get? ?_
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hco.tag q hq

/-- **At slot `q`** (`slotOf pR iR`, `pR` the slots, `iR` `q`, the registers `rs`): region `5` the
slot's 16 bytes, read-only; the environment is well formed, the machine matches, the slot's key is
the index's and its exponent's word is at `slots + 16 q + 8`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_env (h : On c s L m) {pR iR : Reg64}
    {q : Nat} (hq : q < s.mem.g.index.slots.size) (hp : reg m pR = s.hm.gh.index.slots)
    (hi : reg m iR = BitVec.ofNat 64 q) {rs : List (Reg64 × Sym)} (ret : BitVec 64)
    (hrs : ∀ p ∈ rs, m.regs.get64 p.1 =
      p.2.eval (c.env m [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] [5] ret)) :
    let env := c.env m [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] [5] ret
    env.WFRo ∧ Match env (handlerS [16] [5] rs [] [(slotOf pR iR, 5, 0)]) m ∧
      env.load 5 0 8 = (s.mem.g.index.slots[q]!).1.lane.toBitVec ∧
      WordAt m.dmem (s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q) + 8#64) 4
        (s.mem.g.index.slots[q]!).2 := by
  intro env
  have H := h.held
  have hco := H.co
  have hb : (s.hm.gh.index.slots, 16 * s.mem.g.index.slots.size) ∈ s.blocks :=
    gblock (by simp [GPowHdr.blocks, IndexHdr.blocks])
  have hl := H.live _ hb
  have hle : 16 * q + 16 ≤ 16 * s.mem.g.index.slots.size := by omega
  have hwf : env.WFRo := by
    refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro he he' ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨E3.sub_mapped hl.2.1 hle, E3.sub_noWrap hl.2.2 hle (Nat.succ_pos _)⟩
    · simp only [List.mem_singleton] at he; subst he
      exact E3.sub_apart hl.2.2 hle (Nat.succ_pos _) (H.block_fixed hb r hr)
    · exfalso
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hne hro
  have hb5 : env.base 5 = s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  have hn : s.mem.g.index.slots.size ≤ 2 ^ 60 := hco.n_le
  refine ⟨hwf, h.handler_match (by simp) (by simp) hrs (by simp) (fun p hp' ↦ ?_), ?_, hco.exp q hq⟩
  · simp only [List.mem_singleton] at hp'; subst hp'
    show BinOp.apply .add .W64 (env.regs pR) (BinOp.apply .shl .W64 (env.regs iR)
      (BitVec.ofNat 64 4)) = env.base 5 + BitVec.ofInt 64 0
    rw [show env.regs pR = reg m pR from rfl, show env.regs iR = reg m iR from rfl, hp, hi, hb5,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits, BitVec.setWidth_eq]
    rw [show ((BitVec.ofNat 64 4).setWidth 8).toNat &&& 63 = 4 from rfl,
      ProverX64V3Clmul.Hints.FindProof.shl4_ofNat (by omega)]
  · have hw := ProverX64V3Clmul.Hints.wordAt_of_kword (hco.key q hq)
    rw [E1.load_of_wordAt (env := env) (r := 5) (off := 0)
      (by rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

omit [Host] in
/-- **The tag bit clear**: the tag byte `b` of the home slot of `y`, its bit `r & 7` with `r` the
mix past the slot count's bits, clear: `Index.find` misses `y`. -/
theorem find_of_tag_clear {co : Co} {d : DataMem} (hco : co.At d) {y r : BitVec 64}
    (hr : r = mixB y >>> co.e)
    (hc : ((co.t.tags[homeOf co y]!).toBitVec.setWidth 32).getLsbD ((r &&& 7#64).toNat % 32) =
      false) : co.t.find (kOf y) = none := by
  have hbit : (r &&& 7#64).toNat = ((mixB y).toNat >>> co.e) &&& 7 := by
    rw [hr, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl
  rw [hbit] at hc
  have hiff := ProverX64V3Clmul.Hints.FindProof.tagBit_iff (co.t.tags[homeOf co y]!)
    (((mixB y).toNat >>> co.e) &&& 7) (by
      have := Nat.and_le_right (n := (mixB y).toNat >>> co.e) (m := 7); omega)
  refine ProverX64V3Clmul.Hints.FindProof.find_of_tag ?_
  have := mt hiff.mpr (by simpa using hc)
  show co.t.tags[homeOf co y]! &&& (ProverAsm.Model.Hints.home co.n (kOf y)).2 = 0
  rw [hco.tag_eq]
  simpa using this

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
