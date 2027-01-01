module

public import ProverAsm.Witness.X64.FromCommitted.Tail.StepsEnd
public import ProverAsm.Heavy

/-!
# `from_committed` after the tasks, by its contract

`tail_run`: from directive `331` (`TailAt`: the frame's words, RSP, R15, the memory of `Ctx.m0`) the function returns with
`TailPost`, or a failed allocation ends in a stop entry, given `malloc`, `free` and `block_lanes_into`
(`BlockLanesSpec`).
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Contract.KeccakGkr (BlockLanesSpec)
open ProverAsm.Witness.X64.BlockLanes.Into (malloc_mem free_mem)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)

set_option Elab.async false

@[expose] public section

/-- The frame's words at directive `331`, by their offset in the frame's region: the return address and the pushed
registers; `IN_TASK`'s address, the extent, the shape, the slots' `Vec`, the result. -/
def frameVals (x : Ctx) : List (Nat × BitVec 64) :=
  [(224, word x.m0.dmem x.rsp0), (176, x.m0.regs.get64 .rbx), (184, x.m0.regs.get64 .r12),
    (192, x.m0.regs.get64 .r13), (200, x.m0.regs.get64 .r14), (208, x.m0.regs.get64 .r15),
    (216, x.m0.regs.get64 .rbp), (8, x.it), (16, BitVec.ofNat 64 (320000 * x.written)), (40, x.ext),
    (72, BitVec.ofNat 64 x.nLog), (80, BitVec.ofNat 64 x.depth), (136, BitVec.ofNat 64 x.written), (144, x.sv),
    (160, x.res)]

section
variable [Host] {k : Nat} {x : Ctx}

/-- **At directive `331`.** -/
structure TailAt (k : Nat) (x : Ctx) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 331)
  mem : st.data.dmem = x.m0.dmem
  rsp : rspOf st.data = x.fr + 8#64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 x.written
  df : st.data.df = false
  words : ∀ q ∈ frameVals x, WordAt x.m0.dmem (x.fr + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- The ghosts at directive `331`. -/
def tailG (x : Ctx) (j : Nat) : BitVec 64 :=
  match j with
  | 18 => gotAddr "malloc" | 19 => gotAddr "free" | 22 => x.it
  | 23 => BitVec.ofNat 64 (320000 * x.written) | 24 => x.ext | 25 => BitVec.ofNat 64 x.nLog
  | 26 => BitVec.ofNat 64 x.depth | 27 => BitVec.ofNat 64 x.written | 28 => x.sv
  | 29 => BitVec.ofNat 64 x.written
  | j => fixedG x.m0 224 j

theorem tailG_base : BaseG x (tailG x) :=
  ⟨⟨rfl, fixedG_reg x.m0 224 .rdi, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Directive `331` is at its cut.** -/
theorem tail_at (hx : Ok x) {st : MachineState} (h : TailAt k x st) :
    At2 k x.m0 224 x.Out Hn t331 (P331 x) (tailG x) st (rtRel x.own) := by
  have hB := tailG_base (x := x)
  have reg : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (t331.regions (tailG x))[r]? = some (b, n) → r < 5 := fun hb ↦ by
    rcases regions_rs (.inl rfl) hb with h | h | h | h | h | h
    all_goals first | omega | exact absurd h.2.2.2 rs_ne
  have clean := fun {r b n} (hb : (t331.regions (tailG x))[r]? = some (b, n)) {i} (hi : i < n) ↦
    hx.regionClean (c := t331) (.inl rfl) hB (reg hb) hb hi
  have hf := hx.fr_toNat
  obtain ⟨hrN, hiN⟩ := And.intro hx.resArea.2.1 hx.itArea.2.1
  have gotN := fun {l} (hl : l ∈ runtimeSyms) ↦ (hx.rtAt.2.2.1 l hl).2.1
  have hwf : (t331.envAt k (tailG x) st.data).WFRo := by
    refine ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ ?_, fun r r' b b' n n' hr hne hb hb' ↦ ?_⟩
    · rcases regions_rs (c := t331) (.inl rfl) hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
          ⟨-, rfl, rfl⟩ | ⟨-, -, -, h⟩
      · exact hf.2.2
      · rw [hB.1.2.1]; exact hrN
      · exact hiN
      · exact gotN malloc_mem
      · exact gotN free_mem
      · exact absurd h rs_ne
    · show (st.data.dmem.get? _).isSome
      rw [h.mem]; exact (clean hb hi).2.1
    · have hro : r ∉ [3, 4] := hr
      -- a region written and another share no byte
      have fr : ∀ {a : BitVec 64} {m : Nat}, 0 < m → (∀ j < m, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 j)) →
          Apart (tailG x 17) 232 a m := fun hm ha ↦
        apart_of_ne (by decide) hm fun i hi j hj e ↦ ha j hj (e ▸ (hx.frameByte hi).2.1)
      have ar : ∀ {a a' : BitVec 64} {m : Nat} {l : Label}, 0 < m → Area x a m → a' = gotAddr l → l ∈ runtimeSyms →
          Apart a m a' 8 := fun hm ha e hl ↦ apart_of_ne hm (by decide) fun i hi j hj e' ↦
        ha.2.2.1 _ hl j hj (e ▸ e' ▸ Tramp.Run.inRange_add hi)
      have s1 := fr (by decide) fun j hj ↦ (hx.resArea.2.2.2 j hj).1
      have s2 := fr (by decide) fun j hj ↦ (hx.itArea.2.2.2 j hj).1
      have s3 := fr (m := 8) (by decide) fun j hj ↦ (hx.gotClean malloc_mem hj).2.2
      have s4 := fr (m := 8) (by decide) fun j hj ↦ (hx.gotClean free_mem hj).2.2
      have r3 := ar (by decide) hx.resArea rfl malloc_mem
      have r4 := ar (by decide) hx.resArea rfl free_mem
      have i3 := ar (by decide) hx.itArea rfl malloc_mem
      have i4 := ar (by decide) hx.itArea rfl free_mem
      have ri := hx.resIt
      unfold Apart at s1 s2 s3 s4 r3 r4 i3 i4 ri
      have h5 : tailG x 5 = x.res := hB.1.2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hro
      rcases regions_rs (c := t331) (.inl rfl) hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, -, h⟩ <;>
        rcases regions_rs (c := t331) (.inl rfl) hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, h'⟩ <;>
        try first
        | exact absurd h rs_ne
        | exact absurd h' rs_ne
        | exact absurd rfl hne
        | exact absurd rfl hro.1
        | exact absurd rfl hro.2
      · rw [h5]; exact s1
      · exact s2
      · exact s3
      · exact s4
      · rw [h5]; exact s1.symm
      · rw [h5]; exact ri
      · rw [h5]; exact r3
      · rw [h5]; exact r4
      · exact s2.symm
      · rw [h5]; exact ri.symm
      · exact i3
      · exact i4
  refine ⟨h.pc, ⟨fun r ↦ ?_, rfl, BitVec.sub_add_cancel _ _⟩, hwf, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    (frameAlign_ok hx (.inl rfl) rfl hB), Kept.toRel (fun p hp ↦ by rw [h.mem]; exact hp), (fun p _ ↦ by rw [h.mem]),
    fun r b n hb _ i hi ho ↦ ho.elim (clean hb hi).2.2 (clean hb hi).1, (fun r hr ↦ by cases hr),
    ⟨hB, h.mem ▸ hx.rtNow0, h.df⟩⟩
  · rw [← fixedG_reg x.m0 224 r]; cases r <;> rfl
  · simp only [t331, base, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.rsp
    · exact h.r15
  · -- the frame's words and the GOT slots'
    have fr : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ frameVals x → ∀ i < 8,
        st.data.dmem.get? (tailG x 17 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := fun hv i hi ↦ by
      rw [h.mem, BitVec.ofNat_add, ← BitVec.add_assoc, Tramp.Run.byteOf_eq]
      exact (h.words _ hv).byte hi
    have gt : ∀ {l : Label}, l ∈ runtimeSyms → ∀ i < 8, st.data.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! l).toBitVec i) := fun hl i hi ↦ by
      rw [h.mem, Nat.zero_add, Tramp.Run.byteOf_eq]
      exact (hx.rtAt.2.2.1 _ hl).1.byte hi
    have e5 : (t331.env (tailG x) st.data (Host.addrOf (k + t331.ret)).toBitVec).base 1 + BitVec.ofInt 64 0 = x.res := by
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hB.1.2.1
    have e22 : (t331.env (tailG x) st.data (Host.addrOf (k + t331.ret)).toBitVec).base 2 + BitVec.ofInt 64 0 = x.it := by
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
    simp only [t331, base, savedWords, gotWs, wT, fw, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr (o := 224) (v := word x.m0.dmem x.rsp0) (by simp [frameVals]) i hi
    · exact fr (o := 176) (v := x.m0.regs.get64 .rbx) (by simp [frameVals]) i hi
    · exact fr (o := 184) (v := x.m0.regs.get64 .r12) (by simp [frameVals]) i hi
    · exact fr (o := 192) (v := x.m0.regs.get64 .r13) (by simp [frameVals]) i hi
    · exact fr (o := 200) (v := x.m0.regs.get64 .r14) (by simp [frameVals]) i hi
    · exact fr (o := 208) (v := x.m0.regs.get64 .r15) (by simp [frameVals]) i hi
    · exact fr (o := 216) (v := x.m0.regs.get64 .rbp) (by simp [frameVals]) i hi
    · exact gt malloc_mem i hi
    · exact gt free_mem i hi
    · rw [show Sym.eval _ (.ptr 2 0) = _ from e22]; exact fr (o := 8) (v := x.it) (by simp [frameVals]) i hi
    · exact fr (o := 16) (v := BitVec.ofNat 64 (320000 * x.written)) (by simp [frameVals]) i hi
    · exact fr (o := 40) (v := x.ext) (by simp [frameVals]) i hi
    · exact fr (o := 72) (v := BitVec.ofNat 64 x.nLog) (by simp [frameVals]) i hi
    · exact fr (o := 80) (v := BitVec.ofNat 64 x.depth) (by simp [frameVals]) i hi
    · exact fr (o := 136) (v := BitVec.ofNat 64 x.written) (by simp [frameVals]) i hi
    · exact fr (o := 144) (v := x.sv) (by simp [frameVals]) i hi
    · rw [show Sym.eval _ (.ptr 1 0) = _ from e5]; exact fr (o := 160) (v := x.res) (by simp [frameVals]) i hi
  · simp only [t331, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

/-- **`from_committed` after the tasks.** -/
theorem tail_run (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S') (hfs : FreeSpec x.rt x.S')
    (hbl : BlockLanesSpec x.rt x.S') {st : MachineState} (h : TailAt k x st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      TailPost x st'.data) ∨ AtStop st') st := by
  have tail : ∀ {g st}, At2 k x.m0 224 x.Out Hn t362 (P362 x) g st (rtRel x.own) →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
        TailPost x st'.data) ∨ AtStop st') st := fun hA ↦
    (t362_step hp hx hms hA).bind fun _ ⟨_, h1⟩ ↦ (t366_step hp hx h1).bind fun _ h2 ↦ h2.elim (fun h ↦ .done _ (.inr h))
      fun ⟨_, h2⟩ ↦ (t368_step hp hx hfs h2).bind fun _ ⟨_, h3⟩ ↦ (t416_exit hp hx h3).mono fun _ h ↦ .inl h
  refine (t331_step hp hx hms (tail_at hx h)).bind fun _ h1 ↦ ?_
  rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · exact tail h1
  · exact (t344_step hp hx hbl h1).bind fun _ h2 ↦ h2.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h2⟩ ↦
      (t354_step hp hx hfs h2).bind fun _ ⟨_, h3⟩ ↦ (t359_step hp hx h3).bind fun _ ⟨_, h4⟩ ↦ tail h4

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail

#guard_axioms ProverAsm.Witness.X64.FromCommitted.Tail.tail_run
