module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Dispatch
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.XorVec
import ProverAsm.Heavy

/-!
# `open`'s accumulator of the slots' vectors, allocated and cleared (x86-64)

- `AtCall.zeroAt`: a call of `memset` with 0 on a part of a block;
- `SliceEnd.acc`: from the dispatch's end (directive 2235) to the loop over the slots: the block of 196608 bytes, all zero.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)

set_option Elab.async false

@[expose] public section

/-- The accumulator's bytes after the slots below `w`. -/
def accF (a : Nat → Nat → UInt8) : Nat → Nat → UInt8
  | 0 => fun _ ↦ 0
  | w + 1 => fun i ↦ accF a w i ^^^ a w i

/-- **The slots from `w` on are to be added**: the accumulator at `acc` has those below `w`. `bl` are the run's other blocks. -/
structure SumAt [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (sl acc : BitVec 64) (v : Nat → Option (BitVec 64)) (a : Nat → Nat → UInt8) (w i : Nat) (d0 : DataMem)
    (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k c lines ((acc, 196608) :: vecsB v w (c.X.T - w) ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ i st
  rbp : reg st.data .rbp = 64#64
  words : FW c st.data 8 sl.toNat ∧ FW c st.data 16 acc.toNat ∧ FW c st.data 48 64 ∧ FW c st.data 112 c.X.T
  slots : ∀ u, w ≤ u → u < c.X.T → SlotIs sl v a st.data.dmem u
  bytes : ∀ i < 196608, st.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (accF a w i)
  stay : Stay c (tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] d0 st.data.dmem

def acA : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [fwV 720 1, fwV 832 2, ⟨0, 824, 8, .lit 64⟩] [] [(.var 1, 0, 832), (.var 2, 0, 824)]))
def toAcA : To where
  stop := .call rustAllocLabel 2259
  rsp := 8
  regs := [(.rbp, .lit 64), (.rdi, .lit 196608), (.rsi, .lit 8), (.r12, .lit 8), (.r14, .lit 196608), (.rbx, .reg .rbx), (.r15, .reg .r15)]
abbrev acR : List (Reg64 × Sym) := [(.rbp, .lit 64), (.r14, .lit 196608)]
def acB : SState := withB [] (withV [] (libS "memset" [] acR))
def toAcB : To where
  stop := .call "memset" 2307
  rsp := 8
  regs := [(.rbp, .lit 64), (.r14, .lit 196608), (.rdi, .reg .rax), (.rsi, .lit 0), (.rdx, .lit 193536), (.r12, .reg .rax), (.rbx, .reg .rbx), (.r15, .reg .r15)]
  words := [(0, 32, .reg .rax), (0, 64, .lit 64)]
  fr := [(32, 40), (64, 72)]
def dAcB : List (SBool × Bool) := [(.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)), false)]
def toAcC : To where
  stop := .call "memset" 2319
  rsp := 8
  regs := [(.rbp, .lit 64), (.rdi, .bin .add .W64 (.reg .r12) (.lit 193536)), (.rsi, .lit 0), (.rdx, .lit 3072), (.rbx, .reg .rbx), (.r15, .reg .r15)]
def acD : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.rbp, .lit 64)] [fwV 24 0, fwV 32 1]))
def dAcD : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0), true)]
def toAcD : To where
  stop := .at 2333
  regs := [(.rbp, .lit 64), (.rbx, .bin .add .W64 (.var 0) (.reg .rbx)), (.r12, .var 0), (.r14, .bin .add .W64 (.var 1) (.lit 196608))]

end

public section

theorem okacA : walkOk [] 2235 acA [] [toAcA] = true := by decide +kernel
theorem okacB : walkOk [2245] 2259 acB dAcB [toAcB] = true := by decide +kernel
theorem okacC : walkOk [] 2307 acB [] [toAcC] = true := by decide +kernel
theorem okacD : walkOk [2395, 2333] 2319 acD dAcD [toAcD] = true := by decide +kernel
theorem call2258 : (2258, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem okacN : walkOk [] 2259 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0), (.rbp, .lit 64), (.r12, .lit 8), (.r14, .lit 196608)] []) [] [toErr 2250 8] = true := by decide +kernel

/-- `k` slots' `xor` is their elements' sum. -/
theorem accF_val (a : Nat → Nat → UInt8) (j : Nat) : ∀ w, valE (accF a w) j = ((List.range w).map fun u ↦ valE (a u) j).sum
  | 0 => by rw [List.range_zero]; exact ProverX64V3Clmul.KeccakGkr.SlotSlices.valE_zero j
  | w + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← accF_val a j w]
    exact (ProverX64V3Clmul.KeccakGkr.SlotSlices.valE_xor (accF a w) (a w) j).trans (by simp)

/-- A vector's block is one of the run. -/
theorem vec_mem {v : Nat → Option (BitVec 64)} {u : Nat} {p : BitVec 64} (h : v u = some p) : ∀ (n i : Nat), i ≤ u → u < i + n → (p, 196608) ∈ vecsB v i n
  | 0, _, h1, h2 => absurd h2 (by omega)
  | n + 1, i, h1, h2 => by
    unfold vecsB
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [h]; exact List.mem_append_left _ (List.mem_singleton_self _)
    · exact List.mem_append_right _ (vec_mem h n (i + 1) h1 (by omega))

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {inP ptP sl : BitVec 64} {Q : TabPtrs} {x : StepState} {v : Nat → Option (BitVec 64)} {a : Nat → Nat → UInt8}

omit [Host] in
/-- A slot and its vector stay where their bytes stay. -/
theorem SlotIs.keep {d d' : DataMem} {u : Nat} (h : SlotIs sl v a d u) (hu : u < c.X.T) (hs : ∀ q, InRange sl (128 * c.X.T) q → d'.get? q = d.get? q) (hv : ∀ p, v u = some p → ∀ q, InRange p 196608 q → d'.get? q = d.get? q) : SlotIs sl v a d' u := by
  have t : ∀ {o n : Nat}, o + 8 ≤ 24 → WordAt d (slotOf sl u + BitVec.ofNat 64 o) 8 n → WordAt d' (slotOf sl u + BitVec.ofNat 64 o) 8 n := fun ho hw ↦ hw.of_agree fun i hi ↦ hs _ (by
    rw [Prove.add_add_ofNat]; exact slotOf_in hu (inRange_of_lt _ (by omega)))
  rcases h with ⟨h1, h2, h3⟩ | ⟨p, h1, h2⟩
  · exact .inl ⟨h1, t (by decide) h2, h3⟩
  · exact .inr ⟨p, h1, t (by decide) h2.cap, t (by decide) h2.ptr, t (by decide) h2.len, fun i hi ↦ (hv p h1 _ (inRange_of_lt _ hi)).trans (h2.bytes i hi)⟩

/-- **A call of `memset`** with 0 on the `n` bytes at `o` of a block. -/
theorem AtCall.zeroAt {R : MachineState → Prop} (L : Lib c S) (he : OEntry c) {j : Nat} (H : AtCall k c lines bl sp pf pv σ "memset" j st) {b : Region} (hb : b ∈ bl) {o n : Nat} (ho : o + n ≤ b.2) (hn : 0 < n) (hlt : n < 2 ^ 64)
    (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = 0#64) (hdx : reg st.data .rdx = BitVec.ofNat 64 n)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ i < n, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 (o + i)) = some 0) → Kp c σ [(0, 16)] (fun _ ↦ False) (InRange (b.1 + BitVec.ofNat 64 o) n) σ st st' → Reaches st st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hin : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := fun q hq ↦ inRange_sub hq ho
  have hw := ((H.run.block_reg he hb).sub hn ho).2.2.1
  refine withReach (P := fun st' ↦ st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ ORun c lines bl sp pf pv σ st'.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) (InRange (b.1 + BitVec.ofNat 64 o) n)) [(0, 16)] st.data σ st'.data ∧ BytesAt st'.data.dmem (b.1 + BitVec.ofNat 64 o) (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)))
    (fun R hR ↦ H.run.memset L.memset L.fits he H.rsp H.df H.pc (dr := [(0, 16)]) hdi (by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]) hn hw (fun q hq ↦ .inr (.inr ⟨b, hb, hin q hq⟩)) (List.mem_singleton_self _) fun st' h1 h2 h3 h4 h5 ↦ hR st' ⟨h1, h2, h3, h4, h5⟩) fun st' ⟨h1, h2, h3, h4, h5⟩ hre ↦ ?_
  refine cont st' (H.back he h1 h4 (fun q hq ↦ ?_) h3) (fun i hi ↦ ?_) ⟨h2, h4⟩ hre
  · exact fun h ↦ (H.run.block_off he hb (hin q (hq.resolve_left id))).1 h
  · have := h5 i (by simpa using hi)
    rw [hsi] at this
    rw [← Prove.add_add_ofNat, this]
    simp

omit [Host] in
theorem ne_zero_ctz {x : BitVec 64} (h : x ≠ 0) : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0)) ≠ false := by rw [ctz h]; decide

/-- **The accumulator**: from the dispatch's end to the loop over the slots. -/
theorem SliceEnd.acc {Sr : Nat} (hp : Placed openCode k) (he : OEntry c) (L : Lib c S) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (hT0 : 0 < c.X.T) (hT : 128 * c.X.T < 2 ^ 63) (h0 : Reaches s st)
    (H : SliceEnd c lines inP ptP Q x sp pf pv σ sl v a st.data) (hpc : st.pc = Host.addrOf (k + 2235)) {A : MachineState → Prop}
    (cont : ∀ st' acc, SumAt k c lines inP ptP Q sp pf pv sl acc v a 0 2333 st.data.dmem st' → reg st'.data .r12 = slotOf sl 0 → reg st'.data .rbx = sl + BitVec.ofNat 64 (128 * c.X.T) → reg st'.data .r14 = acc + BitVec.ofNat 64 196608 → Reaches s st' →
      Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have A0 : AtL k c lines (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ 2235 st := ⟨⟨H.body.rsp.trans (of_eq c 0), H.body.df, H.body.saved, H.body.run⟩, hpc⟩
  refine A0.goB hp he [] [] (vals [0#64, c.of 816, c.of 808]) (Host.addrOf (k + 2259)).toBitVec (known := []) (dead := []) (walkOk.ex okacA) trivial trivial ap_nil trivial ⟨H.caps.1.at, H.caps.2.at, H.tabs.slots.atv (by decide), trivial⟩ trivial
    ⟨(of_eq c 816).trans (by rfl), (of_eq c 808).trans (by rfl), trivial⟩ trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have C1 := W1.call he A0 (ours0 rfl) (l := rustAllocLabel) (j := 2258 + 1) rfl rfl
  have B1 := W1.blocks he A0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have K1 : Stay c _ [(0, 16)] _ _ := ⟨fun j hj ho ↦ W1.lst.frame j hj ho, B1⟩
  have rg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toAcA.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  refine C1.rustAlloc hra hSr hp he (h0.trans W1.reach) (n := 196608) (al := 8) (by rw [rg (v := .lit 196608) (by simp [toAcA])]; rfl) (by rw [rg (v := .lit 8) (by simp [toAcA])]; rfl) ⟨3, rfl⟩ (by decide) call2258 (cuts := []) (e := 2250) (v := 8) (by decide)
    (kn := [(.rbp, .lit 64), (.r12, .lit 8), (.r14, .lit 196608)]) (fun s2 hs ↦ ⟨(hs _ rfl).trans (rg (r := .rbp) (v := .lit 64) (by simp [toAcA])), (hs _ rfl).trans (rg (r := .r12) (v := .lit 8) (by simp [toAcA])), (hs _ rfl).trans (rg (r := .r14) (v := .lit 196608) (by simp [toAcA])), trivial⟩) okacN
    fun s2 σ2 A2 n2 _ K2 B2 re2 ↦ ?_
  obtain ⟨acc, hacc⟩ : ∃ acc, reg s2.data .rax = acc := ⟨_, rfl⟩
  rw [hacc] at A2 n2
  have r2 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toAcA.regs → calleeSaved r = true → reg s2.data r = v.eval _ := fun h hs ↦ (K2.regs _ hs).trans (rg h)
  -- The first `memset`.
  have g := A2.got he (f := "memset") (by decide)
  refine A2.goB hp he [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2307)).toBitVec (known := acR) (walkOk.ex okacB) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) ⟨r2 (r := .rbp) (v := .lit 64) (by simp [toAcA]) rfl, r2 (r := .r14) (v := .lit 196608) (by simp [toAcA]) rfl, trivial⟩ ⟨g.2, trivial⟩ trivial
    ⟨got_al "memset" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨by show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax) (reg s2.data .rax)) _) ≠ false; rw [hacc]; exact ne_zero_ctz n2, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  have C3 := W3.call he A2 (ours0 rfl) (l := "memset") (j := 2307) rfl rfl
  have B3 := W3.blocks he A2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have mA : (acc, 196608) ∈ (acc, 196608) :: (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) := List.mem_cons_self ..
  have q3 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toAcB.regs → reg s3.data r = v.eval _ := fun h ↦ W3.regs _ h
  have a3 : reg s3.data .r12 = acc := (q3 (v := .reg .rax) (by simp [toAcB])).trans hacc
  refine C3.zeroAt L he mA (o := 0) (n := 193536) (show 0 + 193536 ≤ 196608 by decide) (by decide) (by decide) (((q3 (v := .reg .rax) (by simp [toAcB])).trans hacc).trans (BitVec.add_zero _).symm) (q3 (v := .lit 0) (by simp [toAcB])) (q3 (v := .lit 193536) (by simp [toAcB])) fun s4 A4 z4 K4 R4 ↦ ?_
  -- The second.
  have g4 := A4.got he (f := "memset") (by decide)
  refine A4.goB hp he [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2319)).toBitVec (known := acR) (dead := []) (walkOk.ex okacC) ⟨rfl, trivial⟩ ⟨g4.1, trivial⟩ (ap_ro (by simp))
    ⟨(K4.regs _ rfl).trans (q3 (r := .rbp) (v := .lit 64) (by simp [toAcB])), (K4.regs _ rfl).trans (q3 (r := .r14) (v := .lit 196608) (by simp [toAcB])), trivial⟩ ⟨g4.2, trivial⟩ trivial ⟨got_al "memset" (r := 1) (by decide) rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s5 W5 _ ↦ ?_, trivial⟩
  have C5 := W5.call he A4 (ours0 rfl) (l := "memset") (j := 2319) rfl rfl
  have B5 := W5.blocks he A4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have q5 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toAcC.regs → reg s5.data r = v.eval _ := fun h ↦ W5.regs _ h
  refine C5.zeroAt L he mA (o := 193536) (n := 3072) (show 193536 + 3072 ≤ 196608 by decide) (by decide) (by decide) ?_ (q5 (v := .lit 0) (by simp [toAcC])) (q5 (v := .lit 3072) (by simp [toAcC])) fun s6 A6 z6 K6 R6 ↦ ?_
  · refine (q5 (v := .bin .add .W64 (.reg .r12) (.lit 193536)) (by simp [toAcC])).trans ?_
    show BinOp.apply .add .W64 (reg s4.data .r12) (BitVec.ofNat 64 193536) = _
    rw [addW, K4.regs .r12 rfl, a3]
  -- What each call left.
  have bl2 := (List.pairwise_cons.mp A2.run.blApart).1
  have off : ∀ {o n : Nat}, o + n ≤ 196608 → ∀ b ∈ vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q, ∀ q, InRange b.1 b.2 q → ¬False ∧ ¬InRange (acc + BitVec.ofNat 64 o) n q := fun ho b hb q hq ↦
    ⟨id, fun h ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (bl2 b hb) (A2.run.block_reg he mA).2.2.1 (A2.run.block_reg he (List.mem_cons_of_mem _ hb)).2.2.1 hq (inRange_sub h ho)⟩
  have T : Stay c (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] st.data.dmem s6.data.dmem := by
    have m1 : ∀ b ∈ vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q, b ∈ (acc, 196608) :: (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) := fun _ h ↦ List.mem_cons_of_mem _ h
    have t1 : Stay c (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] st.data.dmem s2.data.dmem := (K1.fit (fun _ h ↦ h) (by decide)).trans ((K2.stay B2).fit (fun _ h ↦ h) (by decide))
    have t3 : Stay c (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] s2.data.dmem s3.data.dmem := ⟨fun j hj ho ↦ W3.lst.frame j hj ho, B3.sub m1⟩
    have t4 := (K4.stay (K4.bl he C3.run m1 (off (o := 0) (n := 193536) (by decide)))).fit (dr' := [(0, 16), (32, 40), (64, 72)]) (fun _ h ↦ h) (by decide)
    have t5 : Stay c (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] s4.data.dmem s5.data.dmem := (⟨fun j hj ho ↦ W5.lst.frame j hj ho, B5.sub m1⟩ : Stay c _ [(0, 16)] _ _).fit (fun _ h ↦ h) (by decide)
    have t6 := (K6.stay (K6.bl he C5.run m1 (off (o := 193536) (n := 3072) (by decide)))).fit (dr' := [(0, 16), (32, 40), (64, 72)]) (fun _ h ↦ h) (by decide)
    exact t1.trans (t3.trans (t4.trans (t5.trans t6)))
  have T3 : Stay c [] [(0, 16)] s3.data.dmem s6.data.dmem := (K4.stay (bl := []) fun _ h ↦ absurd h List.not_mem_nil).trans
    ((⟨fun j hj ho ↦ W5.lst.frame j hj ho, fun _ h ↦ absurd h List.not_mem_nil⟩ : Stay c [] [(0, 16)] _ _).trans (K6.stay fun _ h ↦ absurd h List.not_mem_nil))
  have w16 : FW c s6.data 16 acc.toNat := T3.fw (by decide) (fw_of (W3.fw (o := 32) (v := .reg .rax) (by simp [toAcB]) hacc))
  have w48 : FW c s6.data 48 64 := T3.fw (by decide) (fw_of (W3.fw (o := 64) (v := .lit 64) (x := 64#64) (by simp [toAcB]) rfl))
  have zero : ∀ i < 196608, s6.data.dmem.get? (acc + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    by_cases h : i < 193536
    · have e4 := z4 i h
      rw [Nat.zero_add] at e4
      rw [C5.run.block_keep he mA K6.lst (inRange_of_lt _ hi) id (not_part (.inl h) (by decide) (by omega)), B5 _ mA _ (inRange_of_lt _ hi)]
      exact e4
    · have e6 := z6 (i - 193536) (by omega)
      rwa [show 193536 + (i - 193536) = i by omega] at e6
  have r6 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toAcC.regs → calleeSaved r = true → reg s6.data r = v.eval _ := fun h hs ↦ (K6.regs _ hs).trans (q5 h)
  have e15 : reg s6.data .r15 = BitVec.ofNat 64 c.X.T :=
    (r6 (r := .r15) (v := .reg .r15) (by simp [toAcC]) rfl).trans ((K4.regs .r15 rfl).trans ((q3 (r := .r15) (v := .reg .r15) (by simp [toAcB])).trans ((r2 (r := .r15) (v := .reg .r15) (by simp [toAcA]) rfl).trans H.r15)))
  have ebx : reg s6.data .rbx = BitVec.ofNat 64 (128 * c.X.T) :=
    (r6 (r := .rbx) (v := .reg .rbx) (by simp [toAcC]) rfl).trans ((K4.regs .rbx rfl).trans ((q3 (r := .rbx) (v := .reg .rbx) (by simp [toAcB])).trans ((r2 (r := .rbx) (v := .reg .rbx) (by simp [toAcA]) rfl).trans H.rbx)))
  have w8 := T.fw (o := 8) (m := st.data) (m' := s6.data) (by decide) H.own.1
  have hT' : BitVec.ofNat 64 c.X.T ≠ 0#64 := fun e ↦ by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by show ¬c.X.T = 0; omega)
  have re6 : Reaches s s6 := ((((re2.trans W3.reach).trans R4).trans W5.reach).trans R6)
  refine A6.goB hp he [] [] (vals [sl, acc]) 0 (known := [(.rbp, .lit 64)]) (walkOk.ex okacD) trivial trivial ap_nil ⟨r6 (r := .rbp) (v := .lit 64) (by simp [toAcC]) rfl, trivial⟩ ⟨w8.at, w16.at, trivial⟩ trivial trivial trivial
    ⟨by show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s6.data .r15) (reg s6.data .r15)) _ ≠ true; rw [e15]; exact fun e ↦ absurd ((ctz hT').symm.trans e) (by decide), trivial⟩ ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s7 W7 _ ↦ ?_, trivial⟩
  have B7 := W7.blocks he A6.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have t7 : Stay c ((acc, 196608) :: (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q)) [(0, 16)] s6.data.dmem s7.data.dmem := ⟨fun j hj ho ↦ W7.lst.frame j hj ho, B7⟩
  have T7 : Stay c (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) [(0, 16), (32, 40), (64, 72)] st.data.dmem s7.data.dmem := T.trans (t7.fit (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))
  refine cont s7 acc
    { at_ := ⟨σ2, W7.at he A6 (ours0 rfl) (.inl rfl) rfl⟩
      rbp := W7.regs (.rbp, .lit 64) (by simp [toAcD])
      words := ⟨T7.fw (by decide) H.own.1, t7.fw (by decide) w16, t7.fw (by decide) w48, T7.fw (by decide) H.own.2⟩
      slots := fun u _ hu ↦ (H.slots u hu).keep hu (fun q hq ↦ T7.bl (sl, 128 * c.X.T) (List.mem_append_right _ (List.mem_cons_self ..)) q hq) fun p hp q hq ↦ T7.bl (p, 196608) (List.mem_append_left _ (vec_mem hp _ _ (Nat.zero_le _) (by omega))) q hq
      bytes := fun i hi ↦ (t7.bl _ (List.mem_cons_self ..) _ (inRange_of_lt _ hi)).trans (zero i hi)
      stay := T7.fit (fun _ h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)) (by decide) } ?_ ?_ ?_ (re6.trans W7.reach)
  · exact (W7.regs (.r12, .var 0) (by simp [toAcD])).trans (BitVec.add_zero _).symm
  · refine (W7.regs (.rbx, .bin .add .W64 (.var 0) (.reg .rbx)) (by simp [toAcD])).trans ?_
    show BinOp.apply .add .W64 sl (reg s6.data .rbx) = _
    rw [addW, ebx]
  · refine (W7.regs (.r14, .bin .add .W64 (.var 1) (.lit 196608)) (by simp [toAcD])).trans ?_
    show BinOp.apply .add .W64 acc (BitVec.ofNat 64 196608) = _
    rw [addW]

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.SliceEnd.acc
