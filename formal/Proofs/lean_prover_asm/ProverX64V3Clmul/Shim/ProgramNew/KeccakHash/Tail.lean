module

public import NativeRustcX64.Hasher.FinalizeInv
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Walk
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `keccak_hash`: the last block

From `memcpy`'s call the frame holds `Md`: the state, the copies the code made of its lanes 0 to 13
and lane 14 in R12, and the last block. `memcpy_step` copies the tail over the zero block, `pad_step`
XORs `PAD_FIRST` after it and `PAD_LAST` into its last byte (each `xorb` a walk of one directive,
`xorb_step`), and `fin_step` XORs the block into the rate and calls `keccak_f`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFSpec verifierKeccakFLabel)
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

@[expose] public section

/-- **The last block's stage**: `Fr`; R14 the tail's length `t`; the state `A` in the frame, the
code's copies of its lanes 0 to 13, lane 14 in R12; the block's bytes `P`. -/
structure Md (S : Nat) (m0 : MachineData) (o : Nat) (A : KeccakState) (t : Nat) (P : Nat → UInt8)
    (d : MachineData) : Prop where
  fr : Fr S m0 o d
  r12 : ∀ i < 8, byteOf (reg d .r12) i = fb m0 d (120 + i)
  r14 : reg d .r14 = BitVec.ofNat 64 t
  c0 : ∀ j < 32, fb m0 d (392 + j) = fb m0 d (8 + j)
  c1 : ∀ j < 32, fb m0 d (360 + j) = fb m0 d (40 + j)
  c2 : ∀ j < 32, fb m0 d (424 + j) = fb m0 d (72 + j)
  c3 : ∀ j < 16, fb m0 d (456 + j) = fb m0 d (104 + j)
  st : St m0 d A
  blk : ∀ j < 136, fb m0 d (216 + j) = P j

end

public section

variable {S n t : Nat} {m0 : MachineData} {A : KeccakState} {P P' : Nat → UInt8}

/-- **A step that changes only the last block** keeps the stage. -/
theorem Md.step {o o' : Nat} {d d' : MachineData} (h : Md S m0 o A t P d)
    (hfr : Fr S m0 o' d') (h12 : reg d' .r12 = reg d .r12) (h14 : reg d' .r14 = reg d .r14)
    (hs : ∀ i < 536, 8 ≤ i → ¬(216 ≤ i ∧ i < 352) → fb m0 d' i = fb m0 d i)
    (hb : ∀ j < 136, fb m0 d' (216 + j) = P' j) : Md S m0 o' A t P' d' where
  fr := hfr
  r12 i hi := by rw [h12, h.r12 i hi, hs _ (by omega) (by omega) (by omega)]
  r14 := h14.trans h.r14
  c0 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c0 j hj, hs _ (by omega) (by omega) (by omega)]
  c1 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c1 j hj, hs _ (by omega) (by omega) (by omega)]
  c2 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c2 j hj, hs _ (by omega) (by omega) (by omega)]
  c3 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c3 j hj, hs _ (by omega) (by omega) (by omega)]
  st j hj := by rw [hs _ (by omega) (by omega) (by omega)]; exact h.st j hj
  blk := hb

variable [Host] {k : Nat}

/-! ## `xorb` -/

/-- **`xorb $c, x`**: a walk of one directive from the state whose only region is the byte at `x`. -/
theorem xorb_step (hp : Placed code k) {i c : Nat} {a : Sym} {b : UInt8} {S1 : SState}
    (hw : run code jumpTargets [i + 1] i (init [1] [] (aliases := [(a, (0, 0))])) =
      some [⟨[], S1, .at (i + 1)⟩])
    (hmem : S1.mem = [⟨0, 0, 1, .bin .xor .W8 (.load 0 0 1) (.lit c)⟩])
    (hregs : ∀ r, S1.reg r = some (.reg r)) (hb : byteOf (BitVec.ofNat 64 c) 0 = b)
    {d : MachineData} {x : BitVec 64} (hx : a.eval (Env.ofMachine d [(x, 1)]) = x)
    (hmap : (d.dmem.get? x).isSome) {R : MachineState → Prop}
    (cont : ∀ d' : MachineData, (∀ r, reg d' r = reg d r) →
      (∀ p, p ≠ x → d'.dmem.get? p = d.dmem.get? p) →
      d'.dmem.get? x = some ((d.dmem.get? x).getD 0 ^^^ b) → Kept d.dmem d'.dmem → d'.df = d.df →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + (i + 1))⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + i)⟩ := by
  have hwf : (Env.ofMachine d [(x, 1)]).WFRo :=
    (Env.wf_of (env := Env.ofMachine d [(x, 1)]) ⟨⟨fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]
        exact hmap, by
        show x.toNat + 1 ≤ 2 ^ 64
        have := x.isLt
        omega⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm : Match (Env.ofMachine d [(x, 1)]) (init [1] [] (aliases := [(a, (0, 0))])) d :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
      ⟨by
        show a.eval (Env.ofMachine d [(x, 1)]) = x + BitVec.ofInt 64 0
        rw [hx]
        exact (BitVec.add_zero _).symm, trivial⟩
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl hm ⟨fun st ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨d', pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + (i + 1)) := hpc
  have hm' : Match (Env.ofMachine d [(x, 1)]) S1 d' := hm'
  refine cont d' (fun r ↦ hm'.regs r _ (hregs r)) (fun p hne ↦ ?_) ?_ (hm'.kept_ro hwf) hm'.df
  · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b', sz, hb', h1, h2⟩ ↦ hne ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h1' : x.toNat + 0 ≤ p.toNat := h1
    have h2' : p.toNat < x.toNat + 0 + 1 := h2
    exact BitVec.eq_of_toNat_eq (by omega)
  · have := hm'.mem 0 x 1 rfl 0 (by decide)
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at this
    rw [this, hmem]
    show some (byteOf (BinOp.apply .xor .W8 ((Env.ofMachine d [(x, 1)]).load 0 0 1)
      (BitVec.ofNat 64 c)) 0) = _
    rw [NativeRustcX64.Hasher.Finalize.byteOf_xorW8, byteOf_load (by decide) (by decide), hb]
    show some ((d.dmem.get? (x + BitVec.ofNat 64 0)).getD 0 ^^^ b) = _
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]

omit [Host] in
/-- **An `xorb` on the block's byte `j`** keeps the stage. -/
theorem pad_step (g : Geo S m0 n) {j : Nat} (hj : j < 136) {b : UInt8} {d d' : MachineData}
    (h : Md S m0 8 A t P d) (hr : ∀ r, reg d' r = reg d r)
    (hs : ∀ p, p ≠ frAt m0 + BitVec.ofNat 64 (216 + j) → d'.dmem.get? p = d.dmem.get? p)
    (hx : d'.dmem.get? (frAt m0 + BitVec.ofNat 64 (216 + j)) =
      some ((d.dmem.get? (frAt m0 + BitVec.ofNat 64 (216 + j))).getD 0 ^^^ b))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Md S m0 8 A t (fun i ↦ P i ^^^ (if i = j then b else 0)) d' := by
  have hxN := frAt_add g (o := 216 + j) (by omega)
  have := g.hS; have := g.s
  have hne : ∀ i < 536, i ≠ 216 + j → fb m0 d' i = fb m0 d i := fun i hi hij ↦ by
    rw [fb, fb, hs _ fun he ↦ hij ?_]
    have h1 := congrArg BitVec.toNat he
    rw [frAt_add g hi, hxN] at h1
    omega
  refine h.step (h.fr.step g ((hr _).trans h.fr.rsp) (hr _) (hr _) (fun p hp ↦ hs p fun he ↦ hp ?_)
    hk hdf) (hr _) (hr _) (fun i hi _ hb ↦ hne i hi (by omega)) fun i hi ↦ ?_
  · rw [he, hxN]; omega
  · show fb m0 d' (216 + i) = P i ^^^ (if i = j then b else 0)
    by_cases hij : i = j
    · subst hij
      rw [ite_pos' rfl, ← h.blk i hi, fb, hx, Option.getD_some, fb]
    · rw [ite_neg' hij, hne _ (by omega) (by omega), h.blk i hi, UInt8.xor_zero]

/-! ## `memcpy` -/

/-- **`memcpy` of the tail** over the zero block. -/
theorem memcpy_step {rt : Runtime} {σ : RtState} {bs : List UInt8} {Sm : Nat} (hmc : MemcpySpec rt Sm)
    (hSm : Sm + 528 ≤ S) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {st : MachineState} (hpc : st.pc = Kraken.Labels.label! "memcpy") {pc' : Int64}
    (hret : retOf st.data = pc')
    (h : Md S m0 0 A (bs.length % 136) (fun _ ↦ 0) st.data)
    (hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 216)
    (hrsi : reg st.data .rsi = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (bs.length % 136)) {R : MachineState → Prop}
    (cont : ∀ d, Md S m0 8 A (bs.length % 136)
        (fun j ↦ if j < bs.length % 136 then bs.getD (136 * (bs.length / 136) + j) 0 else 0) d →
      Eventually (step1 Host.exe) R ⟨d, pc'⟩) : Eventually (step1 Host.exe) R st := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hF := frAt_toNat g
  have hrsp0 : rspOf st.data = frAt m0 := h.fr.rsp.trans (BitVec.add_zero _)
  have hD := frAt_add g (o := 216) (by omega)
  -- The tail's place, as numbers.
  have hqt : 136 * (bs.length / 136) + bs.length % 136 = bs.length := Nat.div_add_mod _ _
  have ht : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  generalize 136 * (bs.length / 136) = q at hrsi hqt cont
  generalize bs.length % 136 = t at h hrdx hqt ht cont
  have hN : (reg st.data .rdx).toNat = t := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsrc : ∀ i, reg m0 .rsi + BitVec.ofNat 64 q + BitVec.ofNat 64 i =
      reg m0 .rsi + BitVec.ofNat 64 (q + i) := fun i ↦ Hasher.add_ofNat_add _ _ _
  have hQ : 0 < t → (reg m0 .rsi + BitVec.ofNat 64 q).toNat = (reg m0 .rsi).toNat + q :=
    fun h0 ↦ src_add g (by omega)
  have hQlt := (reg m0 .rsi + BitVec.ofNat 64 q).isLt
  have hd := g.d
  have hmpre : MemcpyPre st.data ∧ StackOk st.data Sm ∧ DataRule rt (CopyMem Sm st.data) st.data := by
    have hin : ∀ p : BitVec 64, (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 → scratchRet m0 S p := fun p hp ↦ by
      have := (rspOf m0).isLt
      unfold scratchRet InRange
      rw [BitVec.toNat_sub, rsp_sub (by omega)]
      omega
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrsp0, hF]; omega, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_,
      ?_, ?_, ?_, ?_⟩, ⟨by rw [hrsp0, hF]; omega, by rw [hrsp0, hF]; omega, fun i hi ↦ ?_⟩,
      .of_inv (.of (by rw [hrsp0, hF]; have := hpre.2.1.1; omega) h.fr.df)
        (rt.inv_frame σ _ _ hpre.1.2.1 fun p hp ↦ h.fr.same p fun hq ↦ hpre.1.2.2.2.1 p (hin p ⟨hq.1, by omega⟩) hp)
        fun p hw ↦ hpre.1.2.2.2.1 p (hin p ?_)⟩
    rotate_right
    · have := p.isLt
      rcases hw with hw | hw
      · unfold InRange at hw
        rw [hrdi, hN, BitVec.toNat_sub, hD] at hw
        omega
      · unfold scratchRet InRange at hw
        rw [BitVec.toNat_sub, hrsp0, rsp_sub (by rw [hF]; omega), hF] at hw
        omega
    · rw [hrsp0, show frAt m0 - BitVec.ofNat 64 0 = frAt m0 from BitVec.sub_zero _]
      exact h.fr.mapped hpre g i (by omega)
    · rw [hN] at hi
      rw [hrdi, Hasher.add_ofNat_add]
      exact h.fr.mapped hpre g _ (by omega)
    · rw [hN] at hi
      rw [hrsi, hsrc, h.fr.src hpre g (by omega)]
      rfl
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ 2 ^ 64
      rw [hrdi, hN, hD]; omega
    · show (reg st.data .rsi).toNat + (reg st.data .rdx).toNat ≤ 2 ^ 64
      rw [hrsi, hN]
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · omega
      · rw [hQ h0]; omega
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ (reg st.data .rsi).toNat ∨
        (reg st.data .rsi).toNat + (reg st.data .rdx).toNat ≤ (reg st.data .rdi).toNat
      rw [hrdi, hrsi, hN, hD]
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · omega
      · have := g.ds (by omega)
        rw [hQ h0]; omega
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ (rspOf st.data).toNat ∨
        (rspOf st.data).toNat + 8 ≤ (reg st.data .rdi).toNat
      rw [hrdi, hN, hD, hrsp0, hF]; omega
    · have hb : (rspOf st.data - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 528 - Sm := by
        rw [hrsp0, rsp_sub (by omega), hF]
      have hi' := toNat_add_ofNat (rspOf st.data - BitVec.ofNat 64 Sm) i (by rw [hb]; omega)
      rw [hb] at hi'
      exact h.fr.kept _ (stack_mapped hpre (by omega) (by omega))
  refine Eventually.bind (Spec.apply hmc hpc hmpre) fun st' ⟨hpc', hrsp', hpost, hdf⟩ ↦ ?_
  obtain ⟨⟨d2, ⟨-, hby, hso, hsv⟩, hscr⟩, hk⟩ := hpost
  obtain ⟨d', pc⟩ := st'
  obtain rfl : pc = pc' := hpc'.trans hret
  rw [hrdi, hrsi, hN] at hby
  rw [hrdi, hN] at hso
  have hrsp2 : rspOf d' = rspOf st.data + 8#64 := hrsp'
  have hscr' : SameOutside d2 d'.dmem (scratch st.data Sm) := hscr
  have hsv' : ∀ r, calleeSaved r = true → reg d' r = reg st.data r := hsv.1
  have hby' : BytesAt d2 (frAt m0 + BitVec.ofNat 64 216)
      (NativeRustcX64.bytesOf st.data.dmem (reg m0 .rsi + BitVec.ofNat 64 q) t) := hby
  have hso' : SameOutside st.data.dmem d2 (InRange (frAt m0 + BitVec.ofNat 64 216) t) := hso
  -- The scratch stack is below the frame.
  have hsc : ∀ p : BitVec 64, scratch st.data Sm p →
      (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 528 := fun p hp ↦ by
    rw [scratch_iff (by rw [hrsp0, hF]; omega), hrsp0, hF] at hp
    omega
  have hin : ∀ p : BitVec 64, InRange (frAt m0 + BitVec.ofNat 64 216) t p →
      (rspOf m0).toNat - 312 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 312 + t := fun p hp ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hD]; omega), hD] at hp
    omega
  have hout : ∀ i < 536, ¬(216 ≤ i ∧ i < 216 + t) → fb m0 d' i = fb m0 st.data i := fun i hi hb ↦ by
    have hiN := frAt_add g hi
    rw [fb, fb, hscr' _ fun hp ↦ by have := hsc _ hp; omega,
      hso' _ fun hp ↦ by have := hin _ hp; omega]
  refine cont d' (h.step (h.fr.step g ?_ (hsv' _ rfl) (hsv' _ rfl) (fun p hp ↦ ?_) hk
    (hdf.trans h.fr.df.symm)) (hsv' _ rfl) (hsv' _ rfl) (fun i hi _ hb ↦ hout i hi (by omega))
    fun j hj ↦ ?_)
  · show rspOf d' = _
    rw [hrsp2, hrsp0]
  · rw [hscr' _ fun hs ↦ hp (by have := hsc _ hs; omega), hso' _ fun hi ↦ hp (by have := hin _ hi; omega)]
  · show fb m0 d' (216 + j) = if j < t then bs.getD (q + j) 0 else 0
    by_cases hjt : j < t
    · have h1 := hby' j (by rw [length_bytesOf]; exact hjt)
      rw [Hasher.add_ofNat_add] at h1
      have h2 : fb m0 d' (216 + j) = (NativeRustcX64.bytesOf st.data.dmem
          (reg m0 .rsi + BitVec.ofNat 64 q) t).getD j 0 := by
        have hiN := frAt_add g (o := 216 + j) (by omega)
        rw [fb, hscr' _ fun hp ↦ by have := hsc _ hp; omega, h1, Option.getD_some, getElem_eq_getD]
      rw [h2, getD_bytesOf _ _ hjt, hsrc, h.fr.src hpre g (by omega),
        Option.getD_some, ite_pos' hjt]
    · rw [hout _ (by omega) (by omega), h.blk j hj, ite_neg' hjt]

/-! ## The last `keccak_f` -/

omit [Host] in
/-- **A lane as the last block's XOR reads it** is the state's: from its copy, from R12 or from the
state. -/
theorem lane_byte [Kraken.Labels] {o j : Nat} {d : MachineData} (h : Md S m0 o A t P d) (hj : j < 136)
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    byteOf ((laneS (j / 8)).eval (Env.ofMachine d ((frAt m0, 536) :: rs) vs ret)) (j % 8) =
      fb m0 d (8 + j) := by
  by_cases h14 : j / 8 = 14
  · rw [laneS, ite_pos' h14]
    show byteOf (reg d .r12) (j % 8) = _
    rw [h.r12 _ (by omega), show 120 + j % 8 = 8 + j by omega]
  · rw [laneS, ite_neg' h14]
    show byteOf ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 (copyOff (8 * (j / 8))) 8)
      (j % 8) = _
    rw [byteOf_frame (by omega), copyOff]
    by_cases h0 : j < 32
    · rw [ite_pos' (by omega), show 392 + 8 * (j / 8) + j % 8 = 392 + j by omega, h.c0 j h0]
    · rw [ite_neg' (by omega)]
      by_cases h1 : j < 64
      · rw [ite_pos' (by omega), show 360 + (8 * (j / 8) - 32) + j % 8 = 360 + (j - 32) by omega,
          h.c1 (j - 32) (by omega), show 40 + (j - 32) = 8 + j by omega]
      · rw [ite_neg' (by omega)]
        by_cases h2 : j < 112
        · rw [ite_pos' (by omega), show 424 + (8 * (j / 8) - 64) + j % 8 = 424 + (j - 64) by omega]
          by_cases h3 : j < 96
          · rw [h.c2 (j - 64) (by omega), show 72 + (j - 64) = 8 + j by omega]
          · rw [show 424 + (j - 64) = 456 + (j - 96) by omega, h.c3 (j - 96) (by omega),
              show 104 + (j - 96) = 8 + j by omega]
        · rw [ite_neg' (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega]

/-- **The last block absorbed**, its bytes `D`'s: XORed into the rate, then `keccak_f`. -/
theorem fin_step (hp : Placed code k) (hkf : VerifierKeccakFSpec) {rt : Runtime} {σ : RtState}
    {bs D : List UInt8} (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {d : MachineData}
    (h : Md S m0 8 A t (fun j ↦ D.getD j 0) d) {R : MachineState → Prop}
    (cont : ∀ d', Fr S m0 8 d' → St m0 d' (keccakF1600 (xorRate A (blockOf D 0))) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 102)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 82)⟩ := by
  have hwf : (Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0) (Host.addrOf (k + 102)).toBitVec).WFRo :=
    h.fr.wf hpre g
  have hm : Match (Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0) (Host.addrOf (k + 102)).toBitVec)
      finS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩ trivial trivial trivial
  refine walk_then hp wFin hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨esp, ebx, ebp, edi⟩ := fin_regs
  have hfr1 : Fr S m0 0 st.data := h.fr.step g
    ((hm1.regs .rsp _ esp).trans (eval_ptr rfl 0)) (hm1.regs .rbx _ ebx)
    (hm1.regs .rbp _ ebp) (walk_low g hm1 hwf rfl fin_low) (hm1.kept_ro hwf) hm1.df
  have hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 8 :=
    (hm1.regs .rdi _ edi).trans (eval_ptr rfl 8)
  have hA : ProverAsm.Statement.Keccak.lanesOf
      (NativeRustcX64.bytesOf st.data.dmem (frAt m0 + BitVec.ofNat 64 8) 200) =
        xorRate A (blockOf D 0) := lanesOf_absorb fun j hj ↦ by
    rw [getD_bytesOf _ _ hj, Hasher.add_ofNat_add]
    show fb m0 st.data (8 + j) = _
    rw [walk_fb hm1 rfl (by omega), fin_state j hj]
    by_cases h136 : j < 136
    · rw [ite_pos' h136, ite_pos' h136]
      simp only [Option.map_some, Option.getD_some]
      rw [show ∀ (env : Env) (a b : Sym), (Sym.bin .xor .W64 a b).eval env = a.eval env ^^^ b.eval env
        from fun env a b ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], byteOf_xor,
        lane_byte h h136, h.st j hj]
      show _ ^^^ byteOf ((Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0)
        (Host.addrOf (k + 102)).toBitVec).load 0 (216 + 8 * (j / 8)) 8) (j % 8) = _
      rw [byteOf_frame (by omega), show 216 + 8 * (j / 8) + j % 8 = 216 + j by omega, h.blk j h136,
        Nat.zero_add]
    · rw [ite_neg' h136, ite_neg' h136]
      exact h.st j hj
  refine call_leaf hpc hkf (kf_pre hpre g hfr1 hrdi) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hfr2, hst2, -⟩ := kf_post g hfr1 hrdi hA hrsp2 hpost
  obtain ⟨d2, pc2⟩ := st2
  obtain rfl : pc2 = Host.addrOf (k + 102) := hpc2
  exact cont d2 hfr2 hst2

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
