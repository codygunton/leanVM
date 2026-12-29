module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNext.Walks
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Closure20
public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Runtime.Ghost.Walks
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `GenericShunt<Map<Range<u32>, walk::<Mem>::{closure#22}>, …>::next` (x86-64): the contract

`shuntNext_spec`: from `ExecError::new`'s contract with `S` bytes of stack, `next` meets
`Callee.ShuntNextSpec` with `S + 224` (four pushes, 184 bytes of locals, the call's return slot).

The walk `wEnt` from the entry (`entEnv`: region 0 the frame, 1 the iterator, 2 `base`, 3 the
program's pointer and the pc) has three leaves: the range done (`none_case`), the cell in range
(`some_case`), and past `MAX_CELLS` the call of `ExecError::new` into the frame (`err_case`). After
the call, the walk `wRet` copies the error to the residual (`copy_case`); its other two leaves are
refuted, as the error's first word is a capacity below `2^63`, not `-1`, and the residual is `Ok`.

The run's effect on the runtime is a chain of `Frame`s (the entry walk's writes, the call's
`RtPost`, the copy's writes), regrouped (`frame_regroup`) into the frame's bytes as scratch and
`start` and the residual as `G`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.ShuntNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecuteWalkNext ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.WalkMem.Callee
open ProverX64V3Clmul.Execute.Word (add_ofInt_zero' add_ofNat_zero' add64_eval ofNat_inj saved_ro)
open ProverX64V3Clmul.Execute.Pop (wordAt_of_write)
open ProverX64V3Clmul.Execute (errConsts errConstRegions)
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverX64V3Clmul.Execute.SegWalk.Keccak (ShuntIn ShuntNextE)
open NativeRustcX64.Sym.Cfg (call_leafSR)

/-! ## Frames and words -/

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {m m' : MachineData}
  {W G W' G' : BitVec 64 → Prop}

/-- **A run's own writes**, `W` and `G`, none the runtime's and none in a GOT slot: the runtime's
state is unchanged. -/
theorem frame_writes (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem) (hgs : GotSlots σ m.dmem)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem fun p ↦ W p ∨ G p)
    (hown : ∀ p, W p ∨ G p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (W (gotAddr l + BitVec.ofNat 64 i) ∨
      G (gotAddr l + BitVec.ofNat 64 i))) :
    Frame rt σ σ W G m m' :=
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp, LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))),
    fun _ hp ↦ .inl hp, GotSlots.of_sameOutside hgs hw hgot, rfl, rfl⟩

/-- **The writes and the gifts renamed**: a write may be named a gift, and a gift that the runtime
does not own at the end a write. -/
theorem frame_regroup (h : Frame rt σ σ' W G m m')
    (hk : KeptOff (fun p ↦ σ.own p ∨ G' p) m.dmem m'.dmem) (hW : ∀ p, W p → W' p ∨ G' p)
    (hG : ∀ p, G p → G' p ∨ (W' p ∧ ¬ σ'.own p)) : Frame rt σ σ' W' G' m m' := by
  obtain ⟨-, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact (hW p h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact (hG p h).elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h.1)
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (hG p h).elim (fun h ↦ .inr (.inr h)) fun h ↦ absurd hp h.2

end

/-- **The error at copied bytes**: memory whose 104 bytes at `a'` are those of a `NewErrAt` at `a`. -/
theorem newErrAt_copy {d d' : DataMem} {a a' : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d a f pc eb)
    (hc : ∀ i < errBytes, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NewErrAt d' a' f pc eb := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, hf, hpc⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a' + BitVec.ofNat 64 o) n v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  refine ⟨cap, ptr, hcap', hlt, cp (o := 8) (n := 8) (by decide) hptr, heb, fun i hi ↦ ?_,
    cp (o := 96) (n := 4) (by decide) hpc⟩
  rw [hc _ (by unfold faultBytes at hi; unfold errBytes; omega)]
  exact hf i hi

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (a + BitVec.ofNat 64 n) n') : Mapped d a (n + n') := fun i hi ↦ by
  by_cases hi' : i < n
  · exact h i hi'
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- A byte in a range of data memory is data memory. -/
theorem mapped_of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- `InRange` as numbers. -/
theorem inR {a p : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) :
    InRange a n p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n :=
  ProverX64V3Clmul.Runtime.inRange_iff h

/-! ## The precondition's numbers -/

/-- The precondition's addresses as numbers, `R` RSP: the stack, the iterator, the program's
pointer, `base` and the residual, apart from the stack (and its `S + 224` bytes below RSP) and as
`next` needs them apart from each other. -/
structure Nums (S R : Nat) (it ep bp res : BitVec 64) : Prop where
  stack : S + 224 ≤ R
  top : R + 8 ≤ 2 ^ 64
  align : R % 16 = 8
  itNw : it.toNat + 32 ≤ 2 ^ 64
  itSt : it.toNat + 32 + (S + 224) ≤ R ∨ R + 8 ≤ it.toNat
  epNw : ep.toNat + 12 ≤ 2 ^ 64
  epSt : ep.toNat + 12 + (S + 224) ≤ R ∨ R + 8 ≤ ep.toNat
  bpNw : bp.toNat + 4 ≤ 2 ^ 64
  bpSt : bp.toNat + 4 + (S + 224) ≤ R ∨ R + 8 ≤ bp.toNat
  resNw : res.toNat + 104 ≤ 2 ^ 64
  resSt : res.toNat + 104 + (S + 224) ≤ R ∨ R + 8 ≤ res.toNat
  itEp : it.toNat + 32 ≤ ep.toNat ∨ ep.toNat + 12 ≤ it.toNat
  itBp : it.toNat + 32 ≤ bp.toNat ∨ bp.toNat + 4 ≤ it.toNat
  startRes : it.toNat + 20 ≤ res.toNat ∨ res.toNat + 104 ≤ it.toNat + 16

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ep bp res prog : BitVec 64}
  {pc base j n : Nat} {m : MachineData}

theorem pre_nums (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    Nums S (rspOf m).toNat (reg m .rdi) ep bp res := by
  obtain ⟨hrt, -, hal, -, -, -, -, -, -, -, -, -, -, houtr, hap, -, -, -, hitnw, hitst, henw, henst,
    hiten, hbpnw, hbpst, hitbp, -, -⟩ := h
  have hT : S + 224 ≤ (rspOf m).toNat := hrt.1.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have hSN : (rspOf m - BitVec.ofNat 64 (S + 224)).toNat = (rspOf m).toNat - (S + 224) :=
    KeccakGkr.toNat_sub_of_le hT
  have hrst := houtr.2.2.2.2
  have hrnw := houtr.2.1
  unfold NoWrap at hitnw henw hbpnw hrnw
  have hi16 : (reg m .rdi + 16#64).toNat = (reg m .rdi).toNat + 16 :=
    KeccakGkr.toNat_add_of_lt (by omega)
  unfold Apart at hitst henst hbpst hiten hitbp hap hrst
  rw [hSN] at hitst henst hbpst hrst
  rw [hi16] at hap
  unfold errBytes at hap hrst hrnw
  exact ⟨hT, htop, hal, hitnw, by omega, henw, by omega, hbpnw, by omega, hrnw, by omega, hiten,
    hitbp, by omega⟩

omit [Host] in
/-- The frame's base, as a number. -/
theorem frame_toNat (h : 224 ≤ (rspOf m).toNat) :
    (stackBelow m shuntFrame).toNat = (rspOf m).toNat - 224 :=
  stackBelow_toNat h

omit [Host] in
/-- A byte of the frame, as a number. -/
theorem frame_off {o : Nat} (h : 224 ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (ho : o < 232) :
    (stackBelow m shuntFrame + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := by
  rw [KeccakGkr.toNat_add_of_lt (by rw [frame_toNat h]; omega), frame_toNat h]

omit [Host] in
/-- The frame's `224` bytes, as numbers. -/
theorem frame_iff (h : 224 ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : InRange (stackBelow m shuntFrame) shuntFrame p ↔
      (rspOf m).toNat - 224 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  rw [inR (by rw [frame_toNat h]; unfold shuntFrame; omega), frame_toNat h]
  unfold shuntFrame
  omega

omit [Host] in
/-- `start`'s 4 bytes, as numbers. -/
theorem start_iff {it : BitVec 64} (h : it.toNat + 32 ≤ 2 ^ 64) {p : BitVec 64} :
    InRange (it + 16#64) 4 p ↔ it.toNat + 16 ≤ p.toNat ∧ p.toNat < it.toNat + 20 := by
  have hi16 : (it + 16#64).toNat = it.toNat + 16 := KeccakGkr.toNat_add_of_lt (by omega)
  rw [inR (by rw [hi16]; omega), hi16]

/-! ## The entry's environment -/

/-- The entry's environment: region 0 the frame and the return address, 1 the iterator, 2 `base`,
3 the program's pointer and the pc, 2 and 3 read-only; the call's return at 38. -/
def entEnv (k : Nat) (m : MachineData) (ep bp : BitVec 64) : Env :=
  { Env.ofMachine m [(stackBelow m shuntFrame, 232), (reg m .rdi, 32), (bp, 4), (ep, 12)]
      (fun _ ↦ 0) (Host.addrOf (k + 38)).toBitVec with roRegions := [2, 3] }

theorem entEnv_regions : (entEnv k m ep bp).regions =
    [(stackBelow m shuntFrame, 232), (reg m .rdi, 32), (bp, 4), (ep, 12)] := rfl

/-- **The entry's environment is well formed.** -/
theorem pre_wf (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    (entEnv k m ep bp).WFRo := by
  obtain ⟨hT, htop, -, hitN, hitS, hepN, hepS, hbpN, hbpS, -, -, hitEp, hitBp, -⟩ := pre_nums h
  obtain ⟨hrt, -, -, hit0, hit8, hj, hn, hres, hprog, hpc, hbase, -⟩ := h
  have hst : StackOk m shuntFrame := StackOk.mono hrt.1 (by unfold shuntFrame; omega)
  have hbN := frame_toNat (m := m) (by omega)
  have hitmap : Mapped m.dmem (reg m .rdi) 32 :=
    mapped_append (mapped_append (mapped_append (mapped_append hit0.1 hit8.1) hj.1) hn.1) hres.1
  refine Env.wf_of_ro ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨hitmap, hitN⟩, ⟨hbase.1, hbpN⟩,
    ⟨mapped_append hprog.1 hpc.1, hepN⟩, trivial⟩ ?_
  intro r r' b b' sz sz' hr hne h1 h2
  rw [entEnv_regions] at h1 h2
  unfold Apart
  match r, r' with
  | 0, 0 | 1, 1 => exact absurd rfl hne
  | 2, _ => exact (hr (show 2 ∈ [2, 3] by decide)).elim
  | 3, _ => exact (hr (show 3 ∈ [2, 3] by decide)).elim
  | _ + 4, _ => simp at h1
  | 0, _ + 4 | 1, _ + 4 => simp at h2
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    try rw [hbN]
    omega

/-- **The entry's loads**: `start`, `end`, `base`, the residual's pointer, `base`'s pointer, the
program's pointer, the program and the pc. -/
theorem pre_loads (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    (entEnv k m ep bp).load 1 16 4 = BitVec.ofNat 64 j ∧
      (entEnv k m ep bp).load 1 20 4 = BitVec.ofNat 64 n ∧
      (entEnv k m ep bp).load 2 0 4 = BitVec.ofNat 64 base ∧ (entEnv k m ep bp).load 1 24 8 = res ∧
      (entEnv k m ep bp).load 1 8 8 = bp ∧ (entEnv k m ep bp).load 1 0 8 = ep ∧
      (entEnv k m ep bp).load 3 0 8 = prog ∧ (entEnv k m ep bp).load 3 8 4 = BitVec.ofNat 64 pc := by
  obtain ⟨-, -, -, hit0, hit8, hj, hn, hres, hprog, hpc, hbase, -⟩ := h
  have hl : ∀ (r : Nat) (a : BitVec 64) (o : Nat) {w v : Nat}, (entEnv k m ep bp).base r = a →
      WordAt m.dmem (a + BitVec.ofNat 64 o) w v → (entEnv k m ep bp).load r o w = BitVec.ofNat 64 v :=
    fun r a o _ _ hb hw ↦ by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
      exact congrArg (BitVec.ofNat 64) hw.2
  have h0 : ∀ {a : BitVec 64} {w v : Nat}, WordAt m.dmem a w v →
      WordAt m.dmem (a + BitVec.ofNat 64 0) w v := fun hw ↦ by rw [add_ofNat_zero']; exact hw
  exact ⟨hl 1 (reg m .rdi) 16 rfl hj, hl 1 (reg m .rdi) 20 rfl hn, hl 2 bp 0 rfl (h0 hbase),
    (hl 1 (reg m .rdi) 24 rfl hres).trans (ofNat_toNat64 res),
    (hl 1 (reg m .rdi) 8 rfl hit8).trans (ofNat_toNat64 bp),
    (hl 1 (reg m .rdi) 0 rfl (h0 hit0)).trans (ofNat_toNat64 ep),
    (hl 3 ep 0 rfl (h0 hprog)).trans (ofNat_toNat64 prog), hl 3 ep 8 rfl hpc⟩

/-- `start`, `end` and `base` are `u32`s. -/
theorem pre_bounds (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    j < 2 ^ 32 ∧ n < 2 ^ 32 ∧ base < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, hj, hn, -, -, -, hbase, -⟩ := h
  exact ⟨hj.2 ▸ WalkNext.wordOf4_lt m.dmem (reg m .rdi + 16#64),
    hn.2 ▸ WalkNext.wordOf4_lt m.dmem (reg m .rdi + 20#64), hbase.2 ▸ WalkNext.wordOf4_lt m.dmem bp⟩

/-- **The machine at the entry matches `entS`.** -/
theorem pre_match (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    Match (entEnv k m ep bp) entS m := by
  obtain ⟨-, -, -, -, hbp, hep, -⟩ := pre_loads (k := k) h
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, (add_ofInt_zero' _).symm, trivial⟩
    trivial trivial ⟨hbp.trans (add_ofInt_zero' _).symm, hep.trans (add_ofInt_zero' _).symm, trivial⟩
  show rspOf m = stackBelow m shuntFrame + BitVec.ofInt 64 ((shuntFrame + 0 : Nat) : Int)
  rw [BitVec.ofInt_natCast, frame_add, BitVec.add_zero]

/-! ## The tests -/

section
variable {env : Env}

/-- The range's test, `start < end` in 32 bits, its negation. -/
theorem range_eval (hs : env.load 1 16 4 = BitVec.ofNat 64 j)
    (he : env.load 1 20 4 = BitVec.ofNat 64 n) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32) :
    (SBool.cmp .ult .W32 (.load 1 16 4) (.load 1 20 4)).not.eval env = !decide (j < n) := by
  have hlt : (SBool.cmp .ult .W32 (.load 1 16 4) (.load 1 20 4)).eval env = decide (j < n) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hs, he, BitVec.ult, low, Width.bits,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hn]
  show (!_) = _
  rw [hlt]

/-- The cell, `start + base`. -/
theorem cell_eval (hs : env.load 1 16 4 = BitVec.ofNat 64 j)
    (hb : env.load 2 0 4 = BitVec.ofNat 64 base) : cellS.eval env = BitVec.ofNat 64 (base + j) := by
  show BinOp.apply .add .W64 (env.load 1 16 4) (env.load 2 0 4) = _
  rw [hs, hb, add64_eval, ← BitVec.ofNat_add, Nat.add_comm]

/-- The test past `MAX_CELLS` (`cmpq $268435455; ja`). -/
theorem past_eval (hs : env.load 1 16 4 = BitVec.ofNat 64 j)
    (hb : env.load 2 0 4 = BitVec.ofNat 64 base) (hcl : base + j < 2 ^ 64) :
    ((SBool.cmp .ult .W64 cellS (.lit 268435455)).not.and
      (SBool.cmp .eq .W64 cellS (.lit 268435455)).not).eval env = decide (2 ^ 28 ≤ base + j) := by
  have hcell := cell_eval hs hb
  have hu : (SBool.cmp .ult .W64 cellS (.lit 268435455)).eval env =
      decide (base + j < 268435455) := by
    show (BitVec.ult (BitVec.setWidth 64 _) (BitVec.setWidth 64 _)) = _
    rw [hcell, BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, BitVec.ult,
      decide_eq_true_iff, decide_eq_true_iff]
    show (BitVec.ofNat 64 (base + j)).toNat < (BitVec.ofNat 64 268435455).toNat ↔ _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt (by norm_num)]
  have hq : (SBool.cmp .eq .W64 cellS (.lit 268435455)).eval env =
      decide (base + j = 268435455) := by
    show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
    rw [hcell, BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ofNat_inj hcl (by norm_num)
  show (!_ && !_) = _
  rw [hu, hq]
  by_cases h1 : base + j < 268435455 <;> by_cases h2 : base + j = 268435455 <;> simp [h1, h2] <;>
    omega

/-- `start + 1`, truncated to 32 bits. -/
theorem start_eval (hs : env.load 1 16 4 = BitVec.ofNat 64 j) (hj : j + 1 < 2 ^ 32) :
    startNext.eval env = BitVec.ofNat 64 (j + 1) := by
  have hadd : (Sym.bin .add .W64 (.load 1 16 4) (.lit 1)).eval env = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (env.load 1 16 4) (BitVec.ofNat 64 1) = _
    rw [hs, add64_eval, ← BitVec.ofNat_add]
  show UnOp.apply .trunc .W32 ((Sym.bin .add .W64 (.load 1 16 4) (.lit 1)).eval env) = _
  rw [hadd]
  exact WalkNext.trunc32_ofNat hj

end

/-! ## The entry walk's leaves -/

/-- **`start` after the entry walk**: `j + 1`. -/
theorem start_word (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {Sy : SState}
    {d : MachineData} (hm : Match (entEnv k m ep bp) Sy d)
    (hw : ∀ i < 4, findWrite 1 (16 + i) Sy.mem = some (startNext, i)) (hjn : j < n) :
    WordAt d.dmem (reg m .rdi + 16#64) 4 (j + 1) := by
  obtain ⟨hs, -⟩ := pre_loads (k := k) h
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := h
  have hnlt := hn.2 ▸ WalkNext.wordOf4_lt m.dmem (reg m .rdi + 20#64)
  have := hm.bytesAt_write (r := 1) (o := 16) (n := 4) (b := reg m .rdi) (sz := 32) rfl
    (by decide) hw
  rw [start_eval hs (by omega)] at this
  have hw := wordAt_of_write this (by rw [BitVec.toNat_ofNat]; omega)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw

/-- **The entry walk's writes**, the frame and `start`: a `Frame` keeping the runtime's state,
and memory the same elsewhere. -/
theorem ent_frame (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {Sy : SState}
    {d : MachineData} (hm : Match (entEnv k m ep bp) Sy d)
    (hS : ∀ w ∈ Sy.mem, (w.r = 0 ∧ w.off + w.n ≤ 224) ∨ (w.r = 1 ∧ w.off = 16 ∧ w.n = 4)) :
    Frame rt σ σ (InRange (stackBelow m shuntFrame) shuntFrame) (InRange (reg m .rdi + 16#64) 4)
      m d ∧ SameOutside m.dmem d.dmem
        (fun p ↦ InRange (stackBelow m shuntFrame) shuntFrame p ∨ InRange (reg m .rdi + 16#64) 4 p) := by
  have hwf := pre_wf (k := k) h
  obtain ⟨hT, htop, -, hitN, -⟩ := pre_nums h
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, hout16, -⟩ := h
  have hbN := frame_toNat (m := m) (by omega)
  have hso : SameOutside m.dmem d.dmem
      (fun p ↦ InRange (stackBelow m shuntFrame) shuntFrame p ∨ InRange (reg m .rdi + 16#64) 4 p) := by
    intro p hp
    refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp ?_
    rw [entEnv_regions] at hb
    rcases hS w hw with ⟨hr, hle⟩ | ⟨hr, ho, hn'⟩
    · rw [hr] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hbN] at h1 h2
      exact .inl ((frame_iff (by omega) htop).2 ⟨by omega, by omega⟩)
    · rw [hr] at hb
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ho, hn'] at h2
      rw [ho] at h1
      exact .inr ((start_iff hitN).2 ⟨by omega, by omega⟩)
  have hscr : ∀ p, InRange (stackBelow m shuntFrame) shuntFrame p → scratchRet m (S + 224) p :=
    fun p h ↦ (KeccakGkr.scratchRet_iff hT htop).2 (by have := (frame_iff (by omega) htop).1 h; omega)
  refine ⟨frame_writes hrt.2.1 hrt.2.2.1 hrt.2.2.2.2.1 (hm.kept_ro hwf) hso ?_ ?_, hso⟩
  · rintro p (h | h)
    · exact hrt.2.2.2.1 p (hscr p h)
    · exact hout16.2.2.1 p ⟨_, List.mem_singleton_self _, h⟩
  · rintro l hl i hi (h | h)
    · exact hrt.2.2.2.2.2 l hl i hi (hscr _ h)
    · exact hout16.2.2.2.1 l hl i hi h

/-- **The entry walk leaves the hole alone**: its writes are to data memory. -/
theorem ent_hole (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {Sy : SState}
    {d : MachineData} (hm : Match (entEnv k m ep bp) Sy d)
    (hS : ∀ w ∈ Sy.mem, (w.r = 0 ∧ w.off + w.n ≤ 224) ∨ (w.r = 1 ∧ w.off = 16 ∧ w.n = 4)) : HoleKept m d :=
  HoleKept.of_sameOutside (ent_frame h hm hS).2 fun _ hp ↦ hp.elim
    (mapped_of_inRange fun i hi ↦ (show StackOk m shuntFrame from StackOk.mono h.1.1 (by unfold shuntFrame; omega)).2.2 i (by omega))
    (mapped_of_inRange h.2.2.2.2.2.1.1)

/-- **A return from the entry walk**: back at the return address, RSP 8 above. -/
theorem ret_ent (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {Sy : SState}
    {st : MachineState} (hm : Match (entEnv k m ep bp) Sy st.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 ((shuntFrame + 8 : Nat) : Int)))
    (hpc : (Stop.ret (.load 0 224 8)).Ok (entEnv k m ep bp) k st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  have hT := (pre_nums h).stack
  obtain ⟨hrt, -⟩ := h
  have hst : StackOk m shuntFrame := StackOk.mono hrt.1 (by unfold shuntFrame; omega)
  refine ⟨?_, ?_⟩
  · simp only [Stop.Ok] at hpc
    rw [hpc]
    exact load_ret (m := m) (rest := [(reg m .rdi, 32), (bp, 4), (ep, 12)]) hst fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact frame_rsp (m0 := m) (m := m) (rest := [(reg m .rdi, 32), (bp, 4), (ep, 12)]) shuntFrame 8

/-- `start` and the residual: not the runtime's. -/
theorem pre_notOwned (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) :
    NotOwned σ [(reg m .rdi + 16#64, 4), (res, errBytes)] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hout16, houtr, -⟩ := h
  rintro p ⟨r, hr, hp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hout16.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩
  · exact houtr.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩

omit [Host] in
/-- The postcondition's register: `u32Arg` of a literal below `2 ^ 32`. -/
theorem u32Arg_of {d : MachineData} {r : Reg64} {v : Nat} (h : reg d r = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 32) : u32Arg d r = v := by
  unfold u32Arg
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The range done**: `None`, nothing written. -/
theorem none_case (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {st : MachineState} (hm : Match (entEnv k m ep bp) wEnt.S0 st.data) (hc : n ≤ j)
    (hpc : (Stop.ret (.load 0 224 8)).Ok (entEnv k m ep bp) k st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ShuntNextPost rt (S + 224) σ res pc base j n m st.data := by
  have hwf := pre_wf (k := k) h
  have hm0 := pre_match (k := k) h
  have hno := pre_notOwned h
  obtain ⟨hmem, hrsp, hrax⟩ := none_leaf
  obtain ⟨hret, hrsp'⟩ := ret_ent h hm hrsp hpc
  have hd : st.data.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  have hsv := saved_ro hm0 hm hwf rfl none_keeps
  obtain ⟨hrt, hdf, -, -, -, hj, -, -, -, -, -, hok, -⟩ := h
  exact ⟨hret, hrsp', hm.df.trans hdf, σ, [],
    ⟨⟨hsv.1, fun p _ hm ↦ by rw [hd]; exact hm⟩,
      ((KeccakGkr.Frame.refl (W := scratch m (S + 224)) hrt).congr hd).2⟩,
    hno, fun b ↦ by simp, fun b hb ↦ by simp at hb,
    .inl ⟨hc, rfl, u32Arg_of (hm.regs .rax _ hrax) (by norm_num), by rw [hd]; exact hj,
      by rw [hd]; exact hok⟩⟩

/-- **The cell in range**: `Some (base + start)`, `start` one more. -/
theorem some_case (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {st : MachineState} (hm : Match (entEnv k m ep bp) wEnt.S2 st.data) (hjn : j < n)
    (hin : base + j < 2 ^ 28) (hpc : (Stop.ret (.load 0 224 8)).Ok (entEnv k m ep bp) k st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ShuntNextPost rt (S + 224) σ res pc base j n m st.data := by
  have hwf := pre_wf (k := k) h
  have hm0 := pre_match (k := k) h
  have hno := pre_notOwned h
  obtain ⟨hs, -, hb, -⟩ := pre_loads (k := k) h
  obtain ⟨hT, htop, -, hitN, -, -, -, -, -, hresN, hresS, -, -, hsr⟩ := pre_nums h
  obtain ⟨hrsp, hrax, hrdx⟩ := some_leaf
  obtain ⟨hret, hrsp'⟩ := ret_ent h hm hrsp hpc
  obtain ⟨hF, hso⟩ := ent_frame h hm some_writes
  have hst := start_word h hm some_start hjn
  have hsv := saved_ro hm0 hm hwf rfl some_keeps
  obtain ⟨-, hdf, -, -, -, -, -, -, -, -, -, hok, -⟩ := h
  refine ⟨hret, hrsp', hm.df.trans hdf, σ, [],
    ⟨⟨hsv.1, fun p _ ↦ hsv.2 p⟩, (hF.mono (fun p h ↦ ?_) fun _ h ↦ .inl h).2⟩,
    hno, fun b ↦ by simp, fun b hb ↦ by simp at hb,
    .inr (.inl ⟨hjn, hin, rfl, u32Arg_of (hm.regs .rax _ hrax) (by norm_num),
      u32Arg_of ((hm.regs .rdx _ hrdx).trans (cell_eval hs hb)) (by omega), hst,
      hok.of_agree fun i hi ↦ hso _ ?_⟩)⟩
  · rw [KeccakGkr.scratch_iff hT]
    have := (frame_iff (by omega) htop).1 h
    omega
  · have hiN : (res + BitVec.ofNat 64 i).toNat = res.toNat + i :=
      KeccakGkr.toNat_add_of_lt (by omega)
    rintro (h' | h')
    · have := (frame_iff (by omega) htop).1 h'
      rw [hiN] at this
      omega
    · have := (start_iff hitN).1 h'
      rw [hiN] at this
      omega

/-! ## The error -/

/-- The postcondition `next` meets at its return, from the entry `m`. -/
abbrev ShuntDone (E : RunCfg) (S : Nat) (σ : RtState) (res : BitVec 64) (pc base j n : Nat)
    (m : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    ShuntNextPost E.rt (S + 224) σ res pc base j n m st.data ∧ HoleKept m st.data) ∨ E.Stp st

/-! ## At the call -/

/-- **At `ExecError::new`'s call** (`wEnt`'s call leaf), from the entry `m`: memory kept mapped,
the same but in the frame and `start`; RSP the frame's base; RDI the error at the frame's `16`,
RCX the fault at its `120`. -/
structure AtCall (m d : MachineData) : Prop where
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem
    (fun p ↦ InRange (stackBelow m shuntFrame) shuntFrame p ∨ InRange (reg m .rdi + 16#64) 4 p)
  rsp : rspOf d = rspOf m - BitVec.ofNat 64 224
  rdi : reg d .rdi = stackBelow m shuntFrame + BitVec.ofNat 64 16
  rcx : reg d .rcx = stackBelow m shuntFrame + BitVec.ofNat 64 120

theorem at_call (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {d : MachineData}
    (hm1 : Match (entEnv k m ep bp) wEnt.S1 d) : AtCall m d := by
  obtain ⟨hrsp1, hrdi1, hrcx1, -⟩ := call_leaf
  refine ⟨hm1.kept_ro (pre_wf h), (ent_frame h hm1 call_writes).2, ?_, ?_, ?_⟩
  · show d.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact add_ofInt_zero' _
  · show d.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hrdi1]
    rfl
  · show d.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ hrcx1]
    rfl

/-- **What `ExecError::new` keeps**: a byte of the entry's memory, none of the runtime's, off the
call's stack and its result (the frame's `16..120`). -/
theorem call_keep (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (A : AtCall m d1)
    (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2) {p : BitVec 64}
    (hmap : (m.dmem.get? p).isSome) (hown : ¬ σ.own p)
    (hp : p.toNat < (rspOf m).toNat - (S + 224) ∨ (rspOf m).toNat - 104 ≤ p.toNat) :
    d2.dmem.get? p = d1.dmem.get? p := by
  have hT := (pre_nums h).stack
  have htop := (pre_nums h).top
  have hr1N : (rspOf d1).toNat = (rspOf m).toNat - 224 := by
    rw [A.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h16N := frame_off (m := m) (o := 16) (by omega) htop (by omega)
  refine hpost.2.2.2.1 p fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hown h
  · rw [KeccakGkr.scratch_iff (by rw [hr1N]; omega), hr1N] at h
    omega
  · rw [A.rdi, inR (by rw [h16N]; unfold errBytes; omega), h16N] at h
    unfold errBytes at h
    omega
  · exact not_isNone_of_isSome (A.kept p hmap) h

/-- **The stack above the frame's locals** (the pushes and the return address): kept by the
call. -/
theorem call_keepAbove (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (A : AtCall m d1)
    (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2) {p : BitVec 64}
    (h1 : (rspOf m).toNat - 32 ≤ p.toNat) (h2 : p.toNat < (rspOf m).toNat + 8) :
    d2.dmem.get? p = d1.dmem.get? p := by
  have hT := (pre_nums h).stack
  have hsr : scratchRet m (S + 224) p :=
    (KeccakGkr.scratchRet_iff hT (pre_nums h).top).2 ⟨by omega, h2⟩
  exact call_keep h A hpost (mapped_of_inRange h.1.1.2.2 hsr) (h.1.2.2.2.1 p hsr) (by omega)

/-- The residual's bytes: off the frame and `start`. -/
theorem res_off (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m) {i : Nat}
    (hi : i < 104) : ¬ (InRange (stackBelow m shuntFrame) shuntFrame (res + BitVec.ofNat 64 i) ∨
      InRange (reg m .rdi + 16#64) 4 (res + BitVec.ofNat 64 i)) := by
  obtain ⟨hT, htop, -, hitN, -, -, -, -, -, hresN, hresS, -, -, hsr⟩ := pre_nums h
  have hiN : (res + BitVec.ofNat 64 i).toNat = res.toNat + i := KeccakGkr.toNat_add_of_lt (by omega)
  rintro (h' | h')
  · have := (frame_iff (by omega) htop).1 h'; rw [hiN] at this; omega
  · have := (start_iff hitN).1 h'; rw [hiN] at this; omega

/-- **The residual after the call**: still `Ok`. -/
theorem call_res (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (A : AtCall m d1)
    (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2) :
    WordAt d2.dmem res 8 (2 ^ 64 - 1) := by
  have hresN := (pre_nums h).resNw
  have hresS := (pre_nums h).resSt
  have hT := (pre_nums h).stack
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hok, -, houtr, -⟩ := h'
  refine hok.of_agree fun i hi ↦ ?_
  have hiN : (res + BitVec.ofNat 64 i).toNat = res.toNat + i := KeccakGkr.toNat_add_of_lt (by omega)
  rw [call_keep h A hpost (houtr.1 i (by unfold errBytes; omega))
      (houtr.2.2.1 _ ⟨_, List.mem_singleton_self _,
        (inR (a := res) (n := errBytes) (by unfold errBytes; omega)).2
          (by rw [hiN]; unfold errBytes; omega)⟩)
      (by rw [hiN]; omega),
    A.same _ (res_off h (by omega))]

/-! ## The copy -/

/-- The copy's environment: region 0 the frame, 1 the residual. -/
abbrev retEnv (m d : MachineData) (res : BitVec 64) : Env :=
  frameEnv m d shuntFrame [(res, errBytes)]

theorem retEnv_wf (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (A : AtCall m d1)
    (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2) : (retEnv m d2 res).WF := by
  obtain ⟨hT, htop, -, -, -, -, -, -, -, hresN, hresS, -⟩ := pre_nums h
  have hst : StackOk m shuntFrame := StackOk.mono h.1.1 (by unfold shuntFrame; omega)
  have hbN := frame_toNat (m := m) (by omega)
  have hrt := h.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, houtr, -⟩ := h
  refine Env.wf_of ⟨⟨fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (hrt.2.2.2.1 _ (by
      have hi' : i < 224 + 8 := hi
      have hfr : shuntFrame = 224 := rfl
      show scratchRet m (S + 224) (stackBelow m shuntFrame + BitVec.ofNat 64 i)
      rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega), hbN]; omega)) id)
        (A.kept _ (hst.2.2 i hi)), frame_noWrap hst⟩,
    ⟨fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (houtr.2.2.1 _ ⟨_, List.mem_singleton_self _, Hints.inRange_off0 hi⟩) id)
      (A.kept _ (houtr.1 i hi)), hresN⟩, trivial⟩ (List.pairwise_pair.2 ?_)
  show Apart (stackBelow m shuntFrame) (shuntFrame + 8) res errBytes
  unfold Apart
  rw [hbN]
  unfold shuntFrame errBytes
  omega

theorem ret_match (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (hm1 : Match (entEnv k m ep bp) wEnt.S1 d1)
    (A : AtCall m d1) (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2)
    (hrsp2 : rspOf d2 = rspOf d1 + 8#64) : Match (retEnv m d2 res) retS d2 := by
  obtain ⟨-, -, -, hrl, -⟩ := pre_loads (k := k) h
  obtain ⟨-, -, -, -, -, hrbx1, -⟩ := call_leaf
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · show rspOf d2 = stackBelow m shuntFrame + BitVec.ofInt 64 8
    rw [hrsp2, A.rsp]
    rfl
  · show d2.regs.get64 .rbx = res + BitVec.ofInt 64 0
    rw [hpost.1.1 .rbx rfl, add_ofInt_zero']
    exact (hm1.regs .rbx _ hrbx1).trans hrl

/-- **The copy wrote only the residual.** -/
theorem copy_same {d2 d3 : MachineData} (hwf : (retEnv m d2 res).WF)
    (hm3 : Match (retEnv m d2 res) wRet.S1 d3) :
    SameOutside d2.dmem d3.dmem (InRange res errBytes) := by
  intro p hp
  refine hm3.get?_mem0_ro hwf.toWFRo fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ hp ?_
  obtain ⟨hr, hle⟩ := copy_writes w hw
  rw [hr, show (retEnv m d2 res).regions =
    [(stackBelow m shuntFrame, shuntFrame + 8), (res, errBytes)] from rfl] at hb'
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact (inR (hwf.noWrap 1 res errBytes rfl)).2 ⟨by omega, by unfold errBytes; omega⟩

/-- **The callee-saved registers at the return**: RBX, R12, R14, R15 popped from the pushes, RBP
and R13 kept. -/
theorem copy_saved (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 d3 : MachineData} {σ' : RtState} (hm1 : Match (entEnv k m ep bp) wEnt.S1 d1)
    (A : AtCall m d1) (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2)
    (hm3 : Match (retEnv m d2 res) wRet.S1 d3) :
    ∀ r, calleeSaved r = true → d3.regs.get64 r = m.regs.get64 r := by
  have hT := (pre_nums h).stack
  have htop := (pre_nums h).top
  obtain ⟨-, -, -, hrbx3, hr123, hr143, hr153, hrbp3, hr133⟩ := copy_leaf
  obtain ⟨-, -, -, -, -, -, hrbp1, hr131⟩ := call_leaf
  obtain ⟨hpush1, hpush2, hpush3, hpush4⟩ := call_pushes
  have hpush : ∀ {r : Reg64} {o : Nat}, 192 ≤ o → o + 8 ≤ 224 →
      (∀ i < 8, findWrite 0 (o + i) wEnt.S1.mem = some (.reg r, i)) →
      (retEnv m d2 res).load 0 o 8 = m.regs.get64 r := fun {r o} h1 h2 hw ↦ by
    have hb := hm1.bytesAt_write (r := 0) (o := o) (n := 8) (v := .reg r)
      (b := stackBelow m shuntFrame) (sz := 232) rfl (by omega) hw
    have hw1 := wordAt_of_write hb (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
    have hoN : (stackBelow m shuntFrame + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o :=
      frame_off (by omega) htop (by omega)
    have hw2 := hw1.of_agree fun i hi ↦ call_keepAbove h A hpost
      (by rw [KeccakGkr.toNat_add_of_lt (by rw [hoN]; omega), hoN]; omega)
      (by rw [KeccakGkr.toNat_add_of_lt (by rw [hoN]; omega), hoN]; omega)
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact (congrArg (BitVec.ofNat 64) hw2.2).trans (ofNat_toNat64 _)
  have hkeepR : ∀ {r : Reg64}, calleeSaved r = true → wEnt.S1.reg r = some (.reg r) →
      wRet.S1.reg r = some (.reg r) → d3.regs.get64 r = m.regs.get64 r := fun hr h1 h3 ↦ by
    rw [hm3.regs _ _ h3]
    show d2.regs.get64 _ = _
    rw [hpost.1.1 _ hr]
    exact hm1.regs _ _ h1
  intro r hr
  cases r <;> (try exact absurd hr (by decide))
  · rw [hm3.regs .rbx _ hrbx3]; exact hpush (by omega) (by omega) hpush1
  · exact hkeepR hr hrbp1 hrbp3
  · rw [hm3.regs .r12 _ hr123]; exact hpush (by omega) (by omega) hpush2
  · exact hkeepR hr hr131 hr133
  · rw [hm3.regs .r14 _ hr143]; exact hpush (by omega) (by omega) hpush3
  · rw [hm3.regs .r15 _ hr153]; exact hpush (by omega) (by omega) hpush4

/-- **The run's effect on the runtime**, from the entry to the return: the frame's bytes (the
call's result among them) its scratch stack, `start` and the residual its `G`; `start` and the
residual not the runtime's after. -/
theorem copy_rt (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 d3 : MachineData} {σ' : RtState} (hm1 : Match (entEnv k m ep bp) wEnt.S1 d1)
    (A : AtCall m d1) (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2)
    (hno' : NotOwned σ' [(reg d1 .rdi, errBytes)]) (hk23 : Kept d2.dmem d3.dmem)
    (hs23 : SameOutside d2.dmem d3.dmem (InRange res errBytes))
    (hsaved : ∀ r, calleeSaved r = true → d3.regs.get64 r = m.regs.get64 r) :
    RtPost rt (S + 224) σ σ'
      (fun p ↦ InRange (reg m .rdi + 16#64) 4 p ∨ InRange res errBytes p) m d3 ∧
      NotOwned σ' [(reg m .rdi + 16#64, 4), (res, errBytes)] := by
  obtain ⟨hT, htop, -, hitN, hitS, -, -, -, -, hresN, hresS, -, -, -⟩ := pre_nums h
  have F1 := (ent_frame h hm1 call_writes).1
  have hno := pre_notOwned h
  have hr1N : (rspOf d1).toNat = (rspOf m).toNat - 224 := by
    rw [A.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h16N := frame_off (m := m) (o := 16) (by omega) htop (by omega)
  have hout1 : ∀ {p : BitVec 64}, InRange (reg d1 .rdi) errBytes p →
      (rspOf m).toNat - 208 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 104 := fun h ↦ by
    rw [A.rdi, inR (by rw [h16N]; unfold errBytes; omega), h16N] at h
    unfold errBytes at h
    omega
  have hresR : ∀ {p : BitVec 64}, InRange res errBytes p ↔
      res.toNat ≤ p.toNat ∧ p.toNat < res.toNat + 104 := inR hresN
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hout16, houtr, -⟩ := h
  have hresOff : ∀ p, InRange res errBytes p → ¬ σ'.own p := fun p h ho ↦ by
    rcases hpost.2.2.2.2.1 p ho with h' | h' | h'
    · exact houtr.2.2.1 p ⟨_, List.mem_singleton_self _, h⟩ h'
    · exact not_isNone_of_isSome (A.kept _ (mapped_of_inRange houtr.1 h)) h'
    · have := hout1 h'; have := hresR.1 h; omega
  have F3 : Frame rt σ' σ' (fun _ ↦ False) (InRange res errBytes) d2 d3 :=
    frame_writes hpost.2.1 hpost.2.2.1 hpost.got hk23
      (fun p hp ↦ hs23 p fun h ↦ hp (.inr h)) (fun p h ↦ h.elim False.elim (hresOff p))
      fun l hl i hi h ↦ h.elim id (houtr.2.2.2.1 l hl i hi)
  have F := (F1.trans (KeccakGkr.Frame.of_post hpost)).trans F3
  have hkd : KeptOff (fun p ↦ σ.own p ∨ False) m.dmem d3.dmem :=
    fun p hp hm ↦ hk23 p (hpost.1.2 p hp (A.kept p hm))
  have F' := frame_regroup F (fun p hp ↦ hkd p fun h ↦ hp (h.imp_right False.elim)) (W' := scratch m (S + 224))
    (G' := fun p ↦ InRange (reg m .rdi + 16#64) 4 p ∨ InRange res errBytes p)
    (by
      rintro p ((h | h) | h)
      · exact .inl (by rw [KeccakGkr.scratch_iff hT]; have := (frame_iff (by omega) htop).1 h; omega)
      · exact .inl (by
          rw [KeccakGkr.scratch_iff (by rw [hr1N]; omega), hr1N] at h
          rw [KeccakGkr.scratch_iff hT]
          omega)
      · exact h.elim)
    (by
      rintro p ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inr ⟨by rw [KeccakGkr.scratch_iff hT]; have := hout1 h; omega,
          hno' p ⟨_, List.mem_singleton_self _, h⟩⟩
      · exact .inl (.inr h))
  refine ⟨⟨⟨hsaved, hkd⟩, F'.2⟩, ?_⟩
  rintro p ⟨r, hr, hp⟩ ho
  have hmp : (d1.dmem.get? p).isSome ∧
      (p.toNat < (rspOf m).toNat - (S + 224) ∨ (rspOf m).toNat + 8 ≤ p.toNat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨A.kept _ (mapped_of_inRange hout16.1 hp), by have := (start_iff hitN).1 hp; omega⟩
    · exact ⟨A.kept _ (mapped_of_inRange houtr.1 hp), by have := hresR.1 hp; omega⟩
  rcases hpost.2.2.2.2.1 p ho with h | h | h
  · exact hno p ⟨r, hr, hp⟩ h
  · exact not_isNone_of_isSome hmp.1 h
  · have := hout1 h; omega

/-- **The residual at the return**: the error `ExecError::new` made, copied, its fault's tag `6`
(`OutOfMemory`). -/
theorem copy_err {d1 d2 d3 : MachineData} {eb : List Region} (hm1 : Match (entEnv k m ep bp) wEnt.S1 d1)
    (A : AtCall m d1) (hwf : (retEnv m d2 res).WF) (hm3 : Match (retEnv m d2 res) wRet.S1 d3)
    (hnew : NewErrAt d2.dmem (reg d1 .rdi)
      (fun i ↦ d1.dmem.get? (reg d1 .rcx + BitVec.ofNat 64 i)) pc eb) :
    ∃ f, NewErrAt d3.dmem res f pc eb ∧ WordAt d3.dmem (res + 24#64) 4 6 := by
  obtain ⟨hcopy, -⟩ := copy_leaf
  have hc : ∀ i < errBytes, d3.dmem.get? (res + BitVec.ofNat 64 i) =
      d2.dmem.get? (reg d1 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := WalkMem.Match.copy_bytes hm3 hcopy (b := res) (sz := errBytes) rfl (by decide)
      (fun i hi ↦ hwf.mapped 0 _ _ rfl (16 + i) (by unfold shuntFrame; omega)) i hi
    rw [Nat.zero_add] at this
    rw [A.rdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this
  have hnew3 := newErrAt_copy hnew hc
  refine ⟨_, hnew3, wordAt_of_write (x := BitVec.ofNat 64 6) (fun i hi ↦ ?_) (by decide)⟩
  have hi4 : i < 4 := by simpa using hi
  obtain ⟨-, -, -, -, -, -, hf3, -⟩ := hnew3
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hf3 i (by unfold faultBytes; omega)]
  show d1.dmem.get? (reg d1 .rcx + BitVec.ofNat 64 i) = _
  rw [A.rcx]
  exact hm1.bytesAt_write (r := 0) (o := 120) (n := 4) (v := .lit 6)
    (b := stackBelow m shuntFrame) (sz := 232) rfl (by omega) call_tag i hi

/-- **`start` at the return**: `j + 1`, kept by the call and the copy. -/
theorem copy_start (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 d3 : MachineData} {σ' : RtState} (hm1 : Match (entEnv k m ep bp) wEnt.S1 d1)
    (A : AtCall m d1) (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2)
    (hs23 : SameOutside d2.dmem d3.dmem (InRange res errBytes)) (hjn : j < n) :
    WordAt d3.dmem (reg m .rdi + 16#64) 4 (j + 1) := by
  have hst1 := start_word h hm1 call_start hjn
  obtain ⟨hT, htop, -, hitN, hitS, -, -, -, -, hresN, hresS, -, -, hsr⟩ := pre_nums h
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hout16, -⟩ := h'
  refine hst1.of_agree fun i hi ↦ ?_
  have hiN : (reg m .rdi + 16#64 + BitVec.ofNat 64 i).toNat = (reg m .rdi).toNat + 16 + i := by
    rw [KeccakGkr.toNat_add_of_lt (by rw [KeccakGkr.toNat_add_of_lt (by omega)]; omega),
      KeccakGkr.toNat_add_of_lt (by omega)]
  rw [hs23 _ (fun h ↦ by
      have := (inR (n := errBytes) hresN).1 h; rw [hiN] at this; unfold errBytes at this; omega),
    call_keep h A hpost (hout16.1 i hi) (hout16.2.2.1 _ ⟨_, List.mem_singleton_self _,
      (start_iff hitN).2 (by rw [hiN]; omega)⟩) (by rw [hiN]; omega)]

/-- **The blocks handed out by the call**, handed out by `next`. -/
theorem copy_handed (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 d3 : MachineData} {σ' : RtState} {eb : List Region} (A : AtCall m d1)
    (hk23 : Kept d2.dmem d3.dmem) (hhand : HandedAll S σ σ' d1 d2 eb) :
    HandedAll (S + 224) σ σ' m d3 eb := by
  intro b hb
  obtain ⟨h1, h2, h3⟩ := hhand b hb
  refine ⟨fun i hi ↦ hk23 _ (h1 i hi), h2, fun i hi ↦ ?_⟩
  obtain ⟨ho, hno2, -⟩ := h3 i hi
  have hold : σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ False :=
    ho.imp_right (Or.imp_left (isNone_of_kept A.kept))
  refine ⟨hold, hno2, fun hsr ↦ ?_⟩
  rcases hold with h' | h' | h'
  · exact h.1.2.2.2.1 _ hsr h'
  · exact not_isNone_of_isSome (mapped_of_inRange h.1.1.2.2 hsr) h'
  · exact h'

/-- The residual is data memory at `ExecError::new`'s return. -/
theorem res_mapped (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    {d1 d2 : MachineData} {σ' : RtState} (A : AtCall m d1)
    (hpost : RtPost rt S σ σ' (InRange (reg d1 .rdi) errBytes) d1 d2) : Mapped d2.dmem res errBytes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, houtr, -⟩ := h
  exact fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (houtr.2.2.1 _ ⟨_, List.mem_singleton_self _, Hints.inRange_off0 hi⟩) id)
    (A.kept _ (houtr.1 i hi))

/-- **The frame's bytes are the run's stack.** -/
theorem frame_stk {E : RunCfg} (hE : E.Walks) (h : ShuntNextPre rt (S + 224) σ ep bp res prog pc base j n m)
    (hI : ShuntIn E σ (S + 224) ep bp res prog m) (d : DataMem) {i : Nat} (hi : i < 232) :
    E.Rd d (stackBelow m shuntFrame + BitVec.ofNat 64 i) ∧ E.Wr d (stackBelow m shuntFrame + BitVec.ofNat 64 i) := by
  have hT := (pre_nums h).stack
  have htop := (pre_nums h).top
  have hbN := frame_toNat (m := m) (by omega)
  exact hE.stk d _ (hI.stk _ (by rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega), hbN]; omega))

/-- **The error copied** to the residual, from `ExecError::new`'s return (38): `None`, `start`
one more, the residual the error of `OutOfMemory` at `pc`. The walk's two other leaves are
refuted: the error's first word is a capacity below `2^63`, not `-1`; the residual is `Ok`. -/
theorem copy_case {E : RunCfg} (hE : E.Walks) (hp : Placed code k) (h : ShuntNextPre E.rt (S + 224) σ ep bp res prog pc base j n m)
    (hI : ShuntIn E σ (S + 224) ep bp res prog m)
    {st1 st2 : MachineState} {σ' : RtState} {eb : List Region}
    (hm1 : Match (entEnv k m ep bp) wEnt.S1 st1.data) (hjn : j < n) (hpast : 2 ^ 28 ≤ base + j)
    (hpc2 : st2.pc = Host.addrOf (k + 38)) (hrsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hdf2 : st2.data.df = false)
    (hpost : RtPost E.rt S σ σ' (InRange (reg st1.data .rdi) errBytes) st1.data st2.data)
    (hhk : HoleKept st1.data st2.data)
    (hno' : NotOwned σ' [(reg st1.data .rdi, errBytes)])
    (hnew : NewErrAt st2.data.dmem (reg st1.data .rdi)
      (fun i ↦ st1.data.dmem.get? (reg st1.data .rcx + BitVec.ofNat 64 i)) pc eb)
    (hswap : LiveSwap σ σ' [] eb) (hhand : HandedAll S σ σ' st1.data st2.data eb) :
    Eventually E.tr (ShuntDone E S σ res pc base j n m) st2 := by
  have A := at_call h hm1
  have hwf2 := retEnv_wf h A hpost
  have hm2 := ret_match h hm1 A hpost hrsp2
  have hok2 := call_res h A hpost
  have hT := (pre_nums h).stack
  have hst : StackOk m shuntFrame := StackOk.mono h.1.1 (by unfold shuntFrame; omega)
  have hnew' := hnew
  obtain ⟨cap, -, hcap, hcaplt, -⟩ := hnew'
  have hA2 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (retEnv m st2.data res).regions[r]? = some (b, n) → ∀ i < n,
      E.Rd st2.data.dmem (b + BitVec.ofNat 64 i) ∧ E.Wr st2.data.dmem (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    rw [show (retEnv m st2.data res).regions = [(stackBelow m shuntFrame, shuntFrame + 8), (res, errBytes)] from rfl] at hb
    match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact frame_stk hE h hI _ hi
    | 1 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact hI.resOwn _ _ (ProverAsm.Runtime.inRange_at _ hi)
    | _ + 2 => simp at hb
  refine hE.walk hp wRet hwf2.toWFRo ⟨trivial, trivial, trivial, trivial⟩ (fun r b n hb i hi ↦ (hA2 r b n hb i hi).1)
    (fun r b n hb _ i hi ↦ (hA2 r b n hb i hi).2) hpc2 hm2
    ⟨?_, ?_, ?_, trivial⟩
  · -- The error's first word `-1`: refuted.
    rintro st3 ⟨-, ⟨hc, -⟩, -⟩
    have hcapl : (Sym.load 0 16 8).eval (retEnv m st2.data res) = BitVec.ofNat 64 cap := by
      show (retEnv m st2.data res).load 0 16 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      exact congrArg (BitVec.ofNat 64) ((A.rdi ▸ hcap).2)
    have : (SBool.cmp .eq .W64 (.load 0 16 8) (.lit 18446744073709551615)).eval
        (retEnv m st2.data res) = false := by
      show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = false
      rw [hcapl, BitVec.setWidth_eq, BitVec.setWidth_eq, beq_eq_false_iff_ne]
      intro he
      have := (ofNat_inj (by omega) (by norm_num)).1 he
      omega
    exact absurd (this.symm.trans hc) (by decide)
  · -- The error copied to the residual.
    rintro st3 ⟨hm3, -, hpc3⟩
    obtain ⟨-, hrsp3, hrax3, -⟩ := copy_leaf
    have hk23 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hs23 := copy_same hwf2 hm3
    have hsame : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
      have htop := (pre_nums h).top
      have hiN : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i :=
        KeccakGkr.toNat_add_of_lt (by omega)
      have hitN := (pre_nums h).itNw
      rw [call_keepAbove h A hpost (by rw [hiN]; omega) (by rw [hiN]; omega), A.same _ ?_]
      rintro (h' | h')
      · have := (frame_iff (by omega) htop).1 h'; rw [hiN] at this; omega
      · have := (start_iff hitN).1 h'; rw [hiN] at this; have := (pre_nums h).itSt; omega
    obtain ⟨hrt', hno3⟩ := copy_rt h hm1 A hpost hno' hk23 hs23 (copy_saved h hm1 A hpost hm3)
    obtain ⟨f, hnew3, h6⟩ := copy_err hm1 A hwf2 hm3 hnew
    simp only [Stop.Ok] at hpc3
    have hhole : HoleKept m st3.data := ((ent_hole h hm1 call_writes).trans hhk).trans
      (HoleKept.of_sameOutside hs23 fun _ hp ↦ mapped_of_inRange (res_mapped h A hpost) hp)
    refine .done _ (.inl ⟨by rw [hpc3]; exact load_ret hst hsame, ?_, ⟨hm3.df.trans hdf2, σ', eb,
      hrt', hno3, hswap, copy_handed h A hk23 hhand,
      .inr (.inr ⟨hjn, hpast, u32Arg_of (hm3.regs .rax _ hrax3) (by norm_num),
        copy_start h hm1 A hpost hs23 hjn, f, hnew3, h6⟩)⟩, hhole⟩)
    show st3.data.regs.get64 .rsp = _
    rw [hm3.regs .rsp _ hrsp3]
    exact frame_rsp shuntFrame 8
  · -- The residual not `Ok`: refuted, it is `-1`.
    rintro st3 ⟨-, ⟨hc, -⟩, -⟩
    have hl : (Sym.load 1 0 8).eval (retEnv m st2.data res) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
      show (retEnv m st2.data res).load 1 0 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf st2.data.dmem (res + BitVec.ofNat 64 0) 8) = _
      rw [add_ofNat_zero', hok2.2]
    have : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval
        (retEnv m st2.data res) = true := by
      show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = true
      rw [hl, BitVec.setWidth_eq, BitVec.setWidth_eq, beq_iff_eq]
      rfl
    exact absurd (this.symm.trans hc) (by decide)

/-- **Past `MAX_CELLS`**: `ExecError::new` into the frame, then the copy (`copy_case`). -/
theorem err_case {E : RunCfg} (hE : E.Walks) (hp : Placed code k) (he : ExecErrorNewE E E.rt S)
    (h : ShuntNextPre E.rt (S + 224) σ ep bp res prog pc base j n m) (hI : ShuntIn E σ (S + 224) ep bp res prog m)
    (hsh : SegWalk.Short E (sitesFoot m.dmem prog)) {st1 : MachineState}
    (hm1 : Match (entEnv k m ep bp) wEnt.S1 st1.data) (hjn : j < n) (hpast : 2 ^ 28 ≤ base + j)
    (hpc1 : (Stop.call execErrorNewLabel 38).Ok (entEnv k m ep bp) k st1) :
    Eventually E.tr (ShuntDone E S σ res pc base j n m) st1 := by
  obtain ⟨-, -, -, -, -, -, hprl, hpcl⟩ := pre_loads (k := k) h
  obtain ⟨hT, htop, hal, hitN, hitS, -⟩ := pre_nums h
  obtain ⟨F1, hs1⟩ := ent_frame h hm1 call_writes
  obtain ⟨-, -, -, hrsi1, hrdx1, -⟩ := call_leaf
  have A := at_call h hm1
  have h' := h
  obtain ⟨hrt, hdf, -, -, -, -, -, -, -, hpc, -, -, hout16, -, -, hsos, hso, hec, -, -, -, -, -, -,
    -, -, hsx, hcx⟩ := h'
  have hst : StackOk m shuntFrame := StackOk.mono hrt.1 (by unfold shuntFrame; omega)
  have hfr : ∀ {p : BitVec 64}, InRange (stackBelow m shuntFrame) shuntFrame p ↔
      (rspOf m).toNat - 224 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := frame_iff (by omega) htop
  have hscr : ∀ {p : BitVec 64}, scratchRet m (S + 224) p ↔
      (rspOf m).toNat - (S + 224) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 :=
    KeccakGkr.scratchRet_iff hT htop
  have hk1 := A.kept
  have hr1 := A.rsp
  have hr1N : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by
    rw [hr1]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have hrdi := A.rdi
  have hrcx := A.rcx
  have hrsi : reg st1.data .rsi = prog := (hm1.regs .rsi _ hrsi1).trans hprl
  have h16N : (stackBelow m shuntFrame + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 224 + 16 :=
    frame_off (by omega) htop (by omega)
  have h120N : (stackBelow m shuntFrame + BitVec.ofNat 64 120).toNat = (rspOf m).toNat - 224 + 120 :=
    frame_off (by omega) htop (by omega)
  have hfmap : ∀ o w, o + w ≤ 232 → Mapped st1.data.dmem (stackBelow m shuntFrame + BitVec.ofNat 64 o) w :=
    fun o w hon i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk1 _ (hst.2.2 (o + i) (by unfold shuntFrame; omega))
  -- `ExecError::new`'s read-only arguments: the fault in the frame, the sites, the strings.
  obtain ⟨hca, hsoff1, hec1⟩ := Closure20.errNew_frame (F := shuntFrame) (o := 120) hT htop
    hrt.2.2.2.1 (by omega) (by decide) hr1 hs1 hso hsx hec fun pr hpr i hi h ↦ by
      obtain ⟨hnw, -, -⟩ := hec.2 _ (List.mem_map_of_mem (f := fun p ↦ (addrOf p.1, p.2.length)) hpr)
      have hap := hcx _ (List.mem_map_of_mem (f := fun p ↦ (addrOf p.1, p.2.length)) hpr)
      dsimp only at hnw hap
      unfold NoWrap at hnw
      unfold Apart at hap
      have hi16 : (reg m .rdi + 16#64).toNat = (reg m .rdi).toNat + 16 :=
        KeccakGkr.toNat_add_of_lt (by omega)
      rw [hi16] at hap
      have := (start_iff hitN).1 h
      rw [KeccakGkr.toNat_add_of_lt (by omega)] at this
      omega
  have hrt1 : RtPre E.rt S σ st1.data :=
    KeccakGkr.RtPre.at_frame hrt F1 (fun p h hs' ↦ by
      have := (start_iff hitN).1 h; have := hscr.1 hs'; omega) hr1
  have hsites : SitesAt st1.data.dmem prog :=
    SitesAt.of_foot (hsos m.dmem fun _ _ ↦ rfl) fun q hq ↦ hs1 q fun h ↦
      h.elim (fun h ↦ (hso q hq).2 (hscr.2 (by have := hfr.1 h; omega))) (hsx q hq)
  have hpre1 : ErrNewPre E.rt S σ st1.data := by
    refine ⟨hrt1, hm1.df.trans hdf, by rw [hr1N]; omega, ?_, by rw [hrcx]; exact hfmap 120 72 (by omega),
      by rw [hrcx]; exact hca, ?_, by rw [hrsi]; exact hsites, by rw [hrsi]; exact hsoff1, hec1⟩
    · rw [hrdi]
      refine ⟨hfmap 16 104 (by omega), by unfold NoWrap errBytes; rw [h16N]; omega,
        fun p ⟨r, hr, hp⟩ ↦ ?_, fun l hl i hi h ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at hr
        subst hr
        dsimp only at hp
        rw [inR (by rw [h16N]; unfold errBytes; omega), h16N] at hp
        exact hrt.2.2.2.1 p (hscr.2 (by unfold errBytes at hp; omega))
      · rw [inR (by rw [h16N]; unfold errBytes; omega), h16N] at h
        exact hrt.2.2.2.2.2 l hl i hi (hscr.2 (by unfold errBytes at h; omega))
      · unfold Apart errBytes
        rw [h16N, KeccakGkr.toNat_sub_of_le (by omega), hr1N]
        omega
    · rw [hrcx, hrdi]
      unfold Apart faultBytes errBytes
      rw [h120N, h16N]
      omega
  have hsr1 : ∀ q, scratchRet st1.data S q → scratchRet m (S + 224) q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega), hr1N] at hq
    exact hscr.2 (by omega)
  have hin : ∀ o w q, o + w ≤ 224 → InRange (stackBelow m shuntFrame + BitVec.ofNat 64 o) w q → scratchRet m (S + 224) q := fun o w q ho hq ↦ by
    have hoN : (stackBelow m shuntFrame + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := frame_off (by omega) htop (by omega)
    rw [inR (by rw [hoN]; omega), hoN] at hq
    exact hscr.2 (by omega)
  have hsub : ∀ q, sitesFoot st1.data.dmem (reg st1.data .rsi) q → sitesFoot m.dmem prog q := fun q hq ↦ by
    rw [hrsi] at hq
    exact sitesFoot_of_agree (fun p hp ↦ hs1 p fun h ↦
      h.elim (fun h ↦ (hso p hp).2 (hscr.2 (by have := hfr.1 h; omega))) (hsx p hp)) hq
  have hErr : ErrIn E σ S st1.data :=
    { stk := fun q hq ↦ hI.stk q (hsr1 q hq)
      out := fun d q hq ↦ hE.stk d q (hI.stk q (hin 16 errBytes q (by decide) (hrdi ▸ hq)))
      fault := fun d q hq ↦ (hE.stk d q (hI.stk q (hin 120 faultBytes q (by decide) (hrcx ▸ hq)))).1
      sites := fun d q hq ↦ hI.sites d q (hsub q hq)
      short := hsh.mono hsub
      consts := hI.consts
      thaw := hI.thaw.call (hs1.mono fun q hq ↦ .inr (hq.elim
          (fun h ↦ .inl ((KeccakGkr.scratch_iff hT).2 (by have := hfr.1 h; omega))) fun h ↦ .inr (.inl (.inl h)))) fun q hq ↦
        hq.imp_right fun h ↦ h.elim (fun h ↦ .inl (by
          rw [KeccakGkr.scratch_iff (by omega), hr1N] at h
          exact (KeccakGkr.scratch_iff hT).2 (by omega))) fun h ↦ .inr (h.elim False.elim fun h ↦ .inr (isNone_of_kept hk1 h)) }
  refine call_leafSR (env := entEnv k m ep bp) (Stp := E.Stp) hpc1 (he σ) ⟨hpre1, hErr⟩
    (fun st2 hpc2 hrsp2 hQ ↦ ?_) (fun st h ↦ .done _ (.inr h))
  obtain ⟨hdf2, σ', eb, hpost, hno', hnew, hswap, hhand, hhk⟩ := hQ
  have hrdx : u32Arg st1.data .rdx = pc :=
    u32Arg_of ((hm1.regs .rdx _ hrdx1).trans hpcl) (hpc.2 ▸ WalkNext.wordOf4_lt m.dmem (ep + 8#64))
  rw [hrdx] at hnew
  exact copy_case hE hp h hI hm1 hjn hpast hpc2 hrsp2 hdf2 hpost hhk hno' hnew hswap hhand

end

/-! ## The contract -/

/-- **`next`'s run** on any run `E`: it calls `ExecError::new` only for a cell past `MAX_CELLS`. -/
public theorem shuntNext_run [Host] {k : Nat} {E : RunCfg} (hE : E.Walks) (hp : Placed code k) {S : Nat} {σ : RtState} {ep bp res prog : BitVec 64}
    {pc base j n : Nat} {m : MachineData} (he : j < n ∧ 2 ^ 28 ≤ base + j → ExecErrorNewE E E.rt S)
    (h : ShuntNextPre E.rt (S + 224) σ ep bp res prog pc base j n m) (hI : ShuntIn E σ (S + 224) ep bp res prog m)
    (hsh : j < n ∧ 2 ^ 28 ≤ base + j → SegWalk.Short E (sitesFoot m.dmem prog)) :
    Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ShuntNextPost E.rt (S + 224) σ res pc base j n m st.data ∧
      HoleKept m st.data) ∨ E.Stp st) ⟨m, Kraken.label! shuntNextLabel⟩ := by
  change Eventually _ _ ({ data := m, pc := Kraken.label! entryLabel } : MachineState)
  rw [hp.label entry_at, entry_zero]
  obtain ⟨hs, hne, hb, -⟩ := pre_loads (k := k) h
  obtain ⟨hj, hn, hbl⟩ := pre_bounds h
  have hr := range_eval hs hne hj hn
  have hq := past_eval hs hb (by omega)
  refine hE.walk hp wEnt (pre_wf (k := k) h) ⟨trivial, rfl, trivial, trivial⟩ (fun r b n hb i hi ↦ ?_) (fun r b n hb hr i hi ↦ ?_) rfl
    (pre_match (k := k) h) ⟨?_, ?_, ?_, trivial⟩
  · rw [entEnv_regions] at hb
    match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact (frame_stk hE h hI _ hi).1
    | 1 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact (hI.iter _ _ (ProverAsm.Runtime.inRange_at _ hi)).1
    | 2 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact hI.bp _ _ (ProverAsm.Runtime.inRange_at _ hi)
    | 3 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact hI.env _ _ (ProverAsm.Runtime.inRange_at _ hi)
    | _ + 4 => simp at hb
  · rw [entEnv_regions] at hb
    match r with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact (frame_stk hE h hI _ hi).2
    | 1 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
      exact (hI.iter _ _ (ProverAsm.Runtime.inRange_at _ hi)).2
    | 2 => exact (hr (show 2 ∈ [2, 3] by decide)).elim
    | 3 => exact (hr (show 3 ∈ [2, 3] by decide)).elim
    | _ + 4 => simp at hb
  · rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    have hd := none_case h hm (by simpa using hr.symm.trans hc) hpc
    exact .done _ (.inl ⟨hd.1, hd.2.1, hd.2.2, ent_hole h hm fun w hw ↦ by rw [none_leaf.1] at hw; cases hw⟩)
  · rintro st ⟨hm, ⟨hc, hc', -⟩, hpc⟩
    have hjn : j < n := by simpa using hr.symm.trans hc'
    have hpast : 2 ^ 28 ≤ base + j := of_decide_eq_true (hq.symm.trans hc)
    exact err_case hE hp (he ⟨hjn, hpast⟩) h hI (hsh ⟨hjn, hpast⟩) hm hjn hpast hpc
  · rintro st ⟨hm, ⟨hc, hc', -⟩, hpc⟩
    have hd := some_case h hm (by simpa using hr.symm.trans hc') (by simpa using hq.symm.trans hc) hpc
    exact .done _ (.inl ⟨hd.1, hd.2.1, hd.2.2, ent_hole h hm some_writes⟩)

/-- **`next` meets `ShuntNextE`** on any run `E`, from `ExecError::new`'s contract on it: `ShuntNextSpec`, and the hole left alone. -/
public theorem shuntNext_E [Host] {k : Nat} {E : RunCfg} (hE : E.Walks) (hp : Placed code k) {S : Nat}
    (he : ExecErrorNewE E E.rt S) : ShuntNextE E E.rt (S + 224) := fun _ _ _ _ _ _ _ _ _ _ ⟨h, hI, hsh⟩ ↦
  shuntNext_run hE hp (fun _ ↦ he) h hI fun _ ↦ hsh

/-- **`next`'s sequential contract** (`ShuntNextSpec`): the program's own run, which stops only in `ExecError::new`, so for a cell past `MAX_CELLS`. -/
public theorem shuntNext_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S : Nat}
    (he : ExecErrorNewAllocSpec rt S) : ShuntNextSpec rt (S + 224) := fun _ _ _ _ _ _ base j n _ h ↦
  (shuntNext_run (E := { seqStopCfg rt with Stp := ProverX64V3Clmul.Runtime.FailStop (j < n ∧ 2 ^ 28 ≤ base + j) }) ⟨(seqStop_walks rt).run, (seqStop_walks rt).stk⟩ hp
    (fun hF σ m h ↦ (he σ m h.1).mono fun _ h ↦ h.imp_right fun h ↦ .inr ⟨hF, h⟩) h ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩,
    fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    fun _ _ _ _ h ↦ h⟩ fun hF ↦ .inl fun _ h ↦ .inr ⟨hF, h⟩).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

#guard_axioms shuntNext_E
#guard_axioms shuntNext_spec

end ProverX64V3Clmul.Execute.WalkMem.ShuntNext
