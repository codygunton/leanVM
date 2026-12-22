module

public import ProverX64V3Clmul.KeccakGkr.Skip.Init

/-!
# An empty slot's weights: the length check and the calls of `malloc` (x86-64)

- `slice_fail_call`: `b158`, the call of `slice_index_fail`, a stop entry.
- `weights_call`: `b7` and `b8`: fewer than `1600` weights panic (`b158`); else RBX the weights and
  the call of `malloc(12800)`, returning to `b9`.
- `hdr_call`: `b17` and `b26`: the previous copy's vector header (capacity `1600`, the block, length
  `1600`) in the frame and the call of `malloc(12800)`.
- `init_run`: `b7` to `b35`, the three allocations and copies, on the runtime's precondition at
  Closure1's entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro load_eq_wordOf pc_cond_false pc_cond_true)
open NativeRustcX64.Sym (findWrite)

public section
variable [Host] {k : Nat}

theorem label_5_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_5" = Host.addrOf (k + b158Offset) :=
  hp.label (j := b158Offset) (by decide +kernel)

/-- **`slice_index_fail`** (`b158`): from `b158`, the frame at RSP, the call of a stop entry. -/
theorem slice_fail_call (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b158Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 33896)] (fun _ ↦ 0)
    (Host.addrOf (k + b158Offset + b158.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
    trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm : Match env fS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from BitVec.ofInt_natCast 64 8, BitVec.sub_add_cancel]
    exact hrsp
  obtain ⟨hx, -⟩ := p158_out
  refine exec_at (b158_in_code.trans hp.1 (by decide)) p158.run hwf (fun _ _ ↦ rfl) hpc hm
    fun st2 _ hpc2 ↦ .done _ ⟨"_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail",
      by simp [stopEntries], ?_⟩
  rw [hx] at hpc2
  exact hpc2.1

omit [Host] in
/-- A C function's GOT slot's bytes, from the word `GotSlots` gives. -/
theorem got_bytes [Kraken.Labels] {env : Env} {r : Nat} {f : Label} (hb : env.base r = gotAddr f)
    (h : WordAt env.mem0 (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat) :
    ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf ((Sym.label f).eval env) i) := fun i hi ↦ by
  rw [hb, Nat.zero_add, WordAt.byte h hi, Sym.byteOf, Nat.pow_mul]
  rfl

/-- The environment of a block from `callS f`: the frame's `33896` bytes from `F - 8` and `f`'s GOT
slot, read-only; the return address `ret`. -/
@[expose] def callEnv [Kraken.Labels] (m : MachineData) (F : BitVec 64) (f : Label) (ret : Int64) :
    Env :=
  { Env.ofMachine m [(F - 8#64, 33896), (gotAddr f, 8)] (fun _ ↦ 0) ret.toBitVec with
    roRegions := [1] }

omit [Host] in
theorem callEnv_wf [Kraken.Labels] {m : MachineData} {F : BitVec 64} {f : Label} {ret : Int64}
    (hfrM : Mapped m.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hgM : Mapped m.dmem (gotAddr f) 8) (hgN : NoWrap (gotAddr f) 8)
    (hap : Apart (F - 8#64) 33896 (gotAddr f) 8) : (callEnv m F f ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 from hfrN⟩, ⟨hgM, hgN⟩, trivial⟩ ?_
  intro r r' b b' n n' hro hne h1 h2
  have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hr0 : r = 0 := by simp only [callEnv, List.mem_singleton] at hro; omega
  subst hr0
  have hr1 : r' = 1 := by omega
  subst hr1
  simp only [callEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact hap

omit [Host] in
theorem callS_match [Kraken.Labels] {m : MachineData} {F : BitVec 64} {f : Label} {ret : Int64}
    (hrsp : rspOf m = F) (hgot : WordAt m.dmem (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat) :
    Match (callEnv m F f ret) (callS f) m := by
  have hb := match_ofMachine_ro (m := m)
    (regions := [(F - 8#64, 33896), (gotAddr f, 8)]) (vars := fun _ ↦ 0)
    (ret := ret.toBitVec) (ro := [1]) (sregions := [33896, 8])
    (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.label (f ++ "@GOTPCREL"), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩
    trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  · exact hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label f) (got_bytes rfl hgot)
  · show reg m .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from BitVec.ofInt_natCast 64 8, BitVec.sub_add_cancel]
    exact hrsp

omit [Host] in
/-- **What a block's writes leave**: from `m`, with its writes all in region 0 of its environment,
from `G`, memory changed only in their byte ranges. -/
theorem sameOutside_of_match [Kraken.Labels] {env : Env} {S : SState} {m m' : MachineData}
    {G : BitVec 64} {sz : Nat} (hwf : env.WFRo) (hm : Match env S m') (hd : env.mem0 = m.dmem)
    (hb : env.regions[0]? = some (G, sz)) (hr : ∀ w ∈ S.mem, w.r = 0) :
    SameOutside m.dmem m'.dmem
      (fun p ↦ ∃ w ∈ S.mem, G.toNat + w.off ≤ p.toNat ∧ p.toNat < G.toNat + w.off + w.n) :=
  fun p hp ↦ by
    rw [hm.get?_mem0_ro hwf fun ⟨w, hw, b, s, hb', h1, h2⟩ ↦ hp ⟨w, hw, by
      rw [hr w hw, hb] at hb'
      obtain ⟨rfl, -⟩ := Option.some.inj hb' |> Prod.mk.inj
      exact ⟨h1, h2⟩⟩, hd]

/-- **The weights' length and the first `malloc`** (`b7`, `b8`): from `b7`, RSP `F`, RCX `run`
whose word `0` is the closure `initS` holding the weights `W` and their count `n`: fewer than `1600`
panic; else at `malloc`'s entry with RDI `12800`, RBX `W`, RSP `F - 8` and the return to `b9`;
memory changed only in the return address. -/
theorem weights_call (hp : Placed code k) {F run initS W : BitVec 64} {n : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hrcx : reg st.data .rcx = run)
    (hrunM : Mapped st.data.dmem run 24) (hrunN : NoWrap run 24)
    (hiM : Mapped st.data.dmem initS 16) (hiN : NoWrap initS 16)
    (hrun : WordAt st.data.dmem run 8 initS.toNat) (hW : WordAt st.data.dmem initS 8 W.toNat)
    (hn : WordAt st.data.dmem (initS + 8#64) 8 n)
    (hapR : Apart (F - 8#64) 33896 run 24) (hapI : Apart (F - 8#64) 33896 initS 16)
    (hgot : WordAt st.data.dmem (gotAddr "malloc") 8 (Kraken.label! "malloc").toBitVec.toNat)
    (hgotN : NoWrap (gotAddr "malloc") 8) (hapG : Apart (F - 8#64) 33896 (gotAddr "malloc") 8) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (1600 ≤ n ∧
      st'.pc = Kraken.label! "malloc" ∧ retOf st'.data = Host.addrOf (k + b9Offset) ∧
      rspOf st'.data = F - 8#64 ∧ reg st'.data .rdi = 12800#64 ∧ reg st'.data .rbx = W ∧
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsp →
        reg st'.data r = reg st.data r) ∧
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (F - 8#64) 8) ∧
      st'.data.df = st.data.df)) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  have hn64 : n < 2 ^ 64 := by
    have h := ProverX64V3Clmul.Pool.GPowers.wordOf_lt st.data.dmem (initS + 8#64) 8
    rw [hn.2] at h
    exact h
  have hfrNW : NoWrap (F - 8#64) 33896 := hfrN
  -- `b7`: the count against `1600`.
  let env7 : Env := { Env.ofMachine st.data [(F - 8#64, 33896), (run, 24), (initS, 16)] with
    roRegions := [1, 2] }
  have hwf7 : env7.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfrM, hfrNW⟩, ⟨hrunM, hrunN⟩, ⟨hiM, hiN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env7, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env7, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;>
      simp only [env7, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hapR
    · exact hapI
  have hl7i : env7.load 1 0 8 = initS := by
    rw [load_of_word rfl (by rw [BitVec.add_zero]; exact hrun), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl7n : env7.load 2 8 8 = BitVec.ofNat 64 n := load_of_word rfl hn
  have hm7 : Match env7 i7S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp
    · show reg st.data .rcx = run + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hrcx]
    · show env7.load 1 0 8 = initS + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hl7i]
  obtain ⟨hx7, hmem7, hrax7, hrdx7, hrsp7, hrcx7, hk7⟩ := i7_out
  refine exec_at_ro (b7_in_code.trans hp.1 (by decide)) i7.run hwf7
    (fun _ h ↦ by rw [hx7] at h; cases h) hpc hm7 fun st1 hm1 hpc1 ↦ ?_
  rw [hx7] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf7 hmem7
  have hrsp1 : reg st1.data .rsp = F := by
    rw [NativeRustcX64.reg, hm1.regs .rsp _ hrsp7]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  have hc7 : ((SBool.cmp .ult .W64 (.load 2 8 8) (.lit 1599)).or
      (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 1599))).eval env7 = decide (n < 1600) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl7n, BitVec.ult,
      show (1599#64 : BitVec 64).toNat = 1599 from rfl]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    rcases (show n < 1599 ∨ n = 1599 ∨ 1600 ≤ n by omega) with h | h | h
    · simp [h, show n < 1600 by omega]
    · subst h
      decide
    · have hne : (BitVec.ofNat 64 n == 1599#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
          show (1599#64 : BitVec 64).toNat = 1599 from rfl] at this
        omega
      simp [show ¬ n < 1599 by omega, hne, show ¬ n < 1600 by omega]
  by_cases hlt : n < 1600
  · -- Fewer than `1600` weights: the panic.
    have hpc1 : st1.pc = Host.addrOf (k + b158Offset) := by
      rw [← label_5_eq hp]
      exact pc_cond_true hpc1 (by rw [hc7]; simp [hlt])
    exact (slice_fail_call hp hpc1 hrsp1 (by rw [hd1]; exact hfrM) hfrN).mono fun _ h ↦ .inl h
  have hpc1 : st1.pc = Host.addrOf (k + b8Offset) :=
    (pc_cond_false hpc1 (by rw [hc7]; simp [hlt])).trans (by rw [Nat.add_assoc, b7_next])
  have hrax1 : reg st1.data .rax = initS := by
    rw [NativeRustcX64.reg, hm1.regs .rax _ hrax7]
    exact hl7i
  have hreg1 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → r ≠ .rcx → reg st1.data r = reg st.data r :=
    fun r h1 h2 h3 h4 ↦ by
      rw [NativeRustcX64.reg, hm1.regs r _ (hk7 r (mem_allRegs r) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3, bne_of_ne h4⟩))]
      rfl
  -- `b8`: RBX the weights, the call.
  let ret8 := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let env8 : Env := { Env.ofMachine st1.data [(F - 8#64, 33896), (initS, 16), (gotAddr "malloc", 8)]
    (fun _ ↦ 0) ret8 with roRegions := [2, 1] }
  have hwf8 : env8.WFRo := by
    rw [← hd1] at hfrM hiM hgot
    refine Env.wf_of_ro ⟨⟨hfrM, hfrNW⟩, ⟨hiM, hiN⟩, ⟨hgot.1, hgotN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env8, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env8, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;>
      simp only [env8, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hapI
    · exact hapG
  have hm8 : Match env8 i8S st1.data := by
    have hb := match_ofMachine_ro (m := st1.data)
      (regions := [(F - 8#64, 33896), (initS, 16), (gotAddr "malloc", 8)]) (vars := fun _ ↦ 0)
      (ret := ret8) (ro := [2, 1]) (sregions := [33896, 16, 8])
      (known := [(.rax, .ptr 1 0), (.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label "malloc@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    · apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "malloc")
      refine got_bytes rfl ?_
      show WordAt st1.data.dmem (gotAddr "malloc") 8 _
      rw [hd1]
      exact hgot
    · show reg st1.data .rax = initS + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hrax1]
    · show reg st1.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
      exact hrsp1
  obtain ⟨hx8, hmem8, hrbx8, hrdi8, hrsp8, hrax8, hk8⟩ := i8_out
  refine exec_at_ro (b8_in_code.trans hp.1 (by decide)) i8.run hwf8 (fun _ _ ↦ rfl)
    hpc1 hm8 fun st2 hm2 hpc2 ↦ .done _ (.inr ⟨by omega, ?_⟩)
  rw [hx8] at hpc2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept_ro hwf8
  have hs2 : SameOutside st1.data.dmem st2.data.dmem (InRange (F - 8#64) 8) := by
    intro p hp'
    refine hm2.get?_mem0_ro hwf8 fun hWr ↦ hp' ?_
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hWr
    rw [hmem8] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only [env8, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    exact ⟨h1, h2⟩
  have hreg2 : ∀ r, r ≠ .rbx → r ≠ .rdi → r ≠ .rsp → r ≠ .rax → reg st2.data r = reg st1.data r :=
    fun r h1 h2 h3 h4 ↦ by
      rw [NativeRustcX64.reg, hm2.regs r _ (hk8 r (mem_allRegs r) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3, bne_of_ne h4⟩))]
      rfl
  refine ⟨hpc2.1, hpc2.2.trans (by rw [Nat.add_assoc, b8_next]), ?_, ?_, ?_,
    fun r h1 h2 h3 h4 h5 h6 ↦ (hreg2 r h2 h5 h6 h1).trans (hreg1 r h1 h4 h6 h3), ?_, ?_,
    hm2.df.trans hm1.df⟩
  · show reg st2.data .rsp = F - 8#64
    rw [NativeRustcX64.reg, hm2.regs .rsp _ hrsp8]
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  · rw [NativeRustcX64.reg, hm2.regs .rdi _ hrdi8]
    rfl
  · rw [NativeRustcX64.reg, hm2.regs .rbx _ hrbx8]
    show env8.load 1 0 8 = W
    rw [load_of_word rfl (by rw [BitVec.add_zero]; exact (show WordAt st1.data.dmem initS 8 W.toNat
      by rw [hd1]; exact hW)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact fun p hp' ↦ hk2 p (by rw [hd1]; exact hp')
  · intro p hp'
    rw [hs2 p hp', hd1]

omit [Host] in
/-- A window of `l` bytes `o` into the range from `G`, as numbers. -/
theorem inRange_win {G p : BitVec 64} {o l : Nat} (h : G.toNat + o + l ≤ 2 ^ 64) (hl : 0 < l) :
    InRange (G + BitVec.ofNat 64 o) l p ↔ G.toNat + o ≤ p.toNat ∧ p.toNat < G.toNat + o + l := by
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]

/-- **A vector's header and the next `malloc`** (`b17`, `b26`): from the block `blk` at `kb`, which
stores the header `[1600, RAX, 1600]` at `o` in the frame and calls `malloc(12800)`; RSP `F`, RAX
the previous copy's block `buf`: at `malloc`'s entry with RDI `12800`, RSP `F - 8` and the return
past the block, the header's three words at `F - 8 + o`; memory changed only in the return address
and the header. -/
theorem hdr_call {blk : List Directive} {kb o : Nat} {S' : SState}
    (hk : blk.IsInfixAt Host.prog kb) (hx : exec blk mallocS = some (S', .call "malloc"))
    (hwr : ∀ w ∈ S'.mem, w.r = 0 ∧ (w.off = 0 ∧ w.n = 8 ∨ o ≤ w.off ∧ w.off + w.n ≤ o + 24))
    (hhdr : ∀ t < 3, ∀ i < 8, findWrite 0 (o + 8 * t + i) S'.mem =
      some ([Sym.lit 1600, .reg .rax, .lit 1600].getD t (.lit 0), i))
    (ho : o + 24 ≤ 33896) (hrdi : S'.reg .rdi = some (.lit 12800))
    (hrsp' : S'.reg .rsp = some (.ptr 0 0)) (hkeep : KeepsBut S' [.rdi, .rsp])
    {F buf : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf kb)
    (hrsp : rspOf st.data = F) (hrax : reg st.data .rax = buf)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hgot : WordAt st.data.dmem (gotAddr "malloc") 8 (Kraken.label! "malloc").toBitVec.toNat)
    (hgotN : NoWrap (gotAddr "malloc") 8) (hapG : Apart (F - 8#64) 33896 (gotAddr "malloc") 8) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! "malloc" ∧
      retOf st'.data = Host.addrOf (kb + blk.length) ∧ rspOf st'.data = F - 8#64 ∧
      reg st'.data .rdi = 12800#64 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsp → reg st'.data r = reg st.data r) ∧
      WordsAt st'.data.dmem (F - 8#64 + BitVec.ofNat 64 o) 3
        (fun t ↦ [1600#64, buf, 1600#64].getD t 0) ∧
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem
        (fun p ↦ InRange (F - 8#64) 8 p ∨ InRange (F - 8#64 + BitVec.ofNat 64 o) 24 p) ∧
      st'.data.df = st.data.df) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  let env := callEnv st.data F "malloc" (Host.addrOf (kb + blk.length))
  have hwf : env.WFRo := callEnv_wf hfrM hfrN hgot.1 hgotN hapG
  have hm : Match env mallocS st.data := callS_match hrsp hgot
  refine exec_at_ro hk hx hwf (fun _ _ ↦ rfl) hpc hm fun st2 hm2 hpc2 ↦
    .done _ ⟨hpc2.1, hpc2.2, ?_, ?_, fun r h1 h2 ↦ ?_, fun t ht ↦ ?_, hm2.kept_ro hwf, ?_, hm2.df⟩
  · show reg st2.data .rsp = F - 8#64
    rw [NativeRustcX64.reg, hm2.regs .rsp _ hrsp']
    show F - 8#64 + BitVec.ofInt 64 0 = F - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  · rw [NativeRustcX64.reg, hm2.regs .rdi _ hrdi]
    rfl
  · rw [NativeRustcX64.reg, hm2.regs r _ (hkeep r (mem_allRegs r) (all_ne2 h1 h2))]
    rfl
  · have hw := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt
      (hm2.bytesAt_write (r := 0) (o := o + 8 * t) (n := 8) rfl (by omega) (hhdr t ht))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hw
    have hv : ([Sym.lit 1600, .reg .rax, .lit 1600].getD t (.lit 0)).eval env =
        [1600#64, buf, 1600#64].getD t 0 := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact hrax
      · rfl
    rwa [hv] at hw
  · intro p hp'
    refine sameOutside_of_match hwf hm2 rfl rfl (fun w hw ↦ (hwr w hw).1) p fun ⟨w, hw, h1, h2⟩ ↦ hp' ?_
    rcases (hwr w hw).2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
    · left
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    · right
      rw [inRange_win (by omega) (by omega)]
      omega

end

end ProverX64V3Clmul.KeccakGkr.Skip
