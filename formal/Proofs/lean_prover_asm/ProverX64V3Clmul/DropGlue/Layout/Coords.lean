module

public import ProverX64V3Clmul.DropGlue.Layout.Exec
public import ProverX64V3Clmul.DropGlue.Layout.Shape
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Shim.Drop.Env
import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<leaf::Coord>>` (x86-64)

`coordsDrop_done`: from the `Vec`'s 24 bytes at RDI, holding `cs` in the blocks `bl` (`VecR`), the drop gives `bl` back
in order and returns (`Shim.Drop.Done`). The function calls itself on the `Vec` of each `sum` coordinate, so its stack
grows by 64 bytes for each level: `Sf + 64 n` bytes below its own frame for coordinates of height at most `n`, `Sf`
those of `free`. The proof is by induction on `n`; `loop_spec` is the loop over the elements.

The first section has what both drops of a `Layout` use of their common frame `cF`.
-/

namespace ProverX64V3Clmul.DropGlue.Layout

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz tz tz_eval cz_eval bytes_of_wordAt kept_of_same)

/-! ## The common frame -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {objs bl d : List Blk} {m0 mp : MachineData} {st : MachineState}

/-- The environment of a block that reads the object `o`. -/
abbrev oEnv (m0 m : MachineData) (o : Blk) (ret : BitVec 64 := 0) : Env := FE cF m0 m [o, (gotAddr "free", 8)] ret

/-- The environment of a block that reads only the frame. -/
abbrev nEnv (m0 m : MachineData) (ret : BitVec 64 := 0) : Env := FE cF m0 m [] ret

section
variable (V : Pre cF rt S σ objs bl m0) (P : Pushed cF rt S σ m0 mp)
include V

theorem oEnv_wf {m : MachineData} (hk : Left σ bl d m0 m.dmem) {o : Blk} (ho : o ∈ objs) (hn : 0 < o.2)
    (ret : BitVec 64) : (oEnv m0 m o ret).WF :=
  wf2 ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩ (V.area_obj (st := ⟨m, 0⟩) hk ho within_self hn)
    (V.area_got (st := ⟨m, 0⟩) hk) (V.apart_og ho within_self hn)

theorem nEnv_wf {m : MachineData} (hk : Left σ bl d m0 m.dmem) (ret : BitVec 64) : (nEnv m0 m ret).WF :=
  wf0 ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩

omit V in
theorem match_n (B : Tail cF rt S σ bl m0 mp d st) (ret : BitVec 64) : Match (nEnv m0 st.data ret) nS st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨B.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial

include P in
theorem match_o (B : Tail cF rt S σ bl m0 mp d st) {o : Blk} {r : Reg64} (hr : st.data.regs.get64 r = o.1)
    (ret : BitVec 64) : Match (oEnv m0 st.data o ret) (oS o.2 r) st.data :=
  m_got (r := 1) ret (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨B.rsp.trans frm8.symm, hr.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩)
    rfl fun j hj ↦ (B.get_got V P hj).trans (bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1 j hj)

include P in
/-- A word of an object in a run: its entry value. -/
theorem load_o (B : Tail cF rt S σ bl m0 mp d st) {o : Blk} (ho : o ∈ objs) {k : Nat} (hk : k + 8 ≤ o.2)
    (ret : BitVec 64) :
    (oEnv m0 st.data o ret).load 1 k 8 = BitVec.ofNat 64 (wordOf m0.dmem (o.1 + BitVec.ofNat 64 k) 8) := by
  rw [load_rest (r := 0) (b := o.1) (sz := o.2) rfl,
    B.wordOf_obj V P ho (within_add (V.obj o ho).2.1 hk (by decide))]

include P in
/-- **The bytes of a block not given back**, after a call's push: their entry values. -/
theorem pushed_blk (B : Tail cF rt S σ bl m0 mp d st) {m : MachineData}
    (hs : SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8)) {b : Blk} (hb : b ∈ bl) (hbd : b ∉ d)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : m.dmem.get? q = m0.dmem.get? q := by
  refine (hs q fun hin ↦ V.blk_off hb hq ?_).trans (B.get_blk V P hb hbd hq)
  have hT := V.T; have ht := V.top
  have h1 : (rspOf st.data).toNat = (rspOf m0).toNat - cF.P := by
    rw [B.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have hP : cF.P = 56 := rfl
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (S := 8) (by omega)) (by omega)] at hin
  rw [scratchRet_iff V.T V.top]
  omega

end

omit [Host] in
/-- Every callee-saved register is pushed. -/
theorem cover {Sx : SState} : Cover cF m0 st Sx :=
  Cover.of fun r hr ↦ by
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩

omit [Host] in
theorem mem_sRegs {r : Reg64} (h : calleeSaved r = true) : r ∈ sRegs := by
  cases r <;> first
    | exact absurd h (by decide)
    | simp

omit [Host] in
/-- One less, by adding `2^64 - 1`. -/
theorem dec_ofNat {n : Nat} (h : 0 < n) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + BitVec.ofNat 64 18446744073709551615 = 0#64 by decide, BitVec.add_zero]

omit [Host] in
/-- Adding `2^64 - 1` carries exactly for a count that is not `0`. -/
theorem carry_dec {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n) = decide (0 < n) := by
  by_cases h : n = 0
  · subst h; decide
  rw [decide_eq_true (Nat.pos_of_ne_zero h)]
  refine bne_iff_ne.mpr fun e ↦ ?_
  rw [low_W64, low_W64] at e
  change (((BitVec.ofNat 64 18446744073709551615 + BitVec.ofNat 64 n).toNat : Nat) : Int) =
    ((BitVec.ofNat 64 18446744073709551615).toNat : Nat) + ((BitVec.ofNat 64 n).toNat : Nat) at e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  omega

omit [Host] in
/-- `cmpl $6` on a 32-bit word. -/
theorem lt6 {w : Nat} (hw : w < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 w) (BitVec.ofNat 64 6) = decide (w < 6) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  change decide (((BitVec.ofNat 64 w).setWidth 32).toNat < ((BitVec.ofNat 64 6).setWidth 32).toNat) = true ↔ _
  rw [decide_eq_true_iff, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem off_zero (p : BitVec 64) : off p (32 * 0) = p := by
  rw [Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
theorem step32 (e : BitVec 64) : BitVec.ofNat 64 32 + (e + BitVec.ofNat 64 40) = e + BitVec.ofNat 64 32 +
    BitVec.ofNat 64 40 := by
  rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 32) e]

/-- **The contract that a drop's caller uses** of `drop_glue::<Vec<Coord>>`, for the coordinates `cs` with `S` bytes for
its calls. -/
@[expose] def CallSpec (rt : Runtime) (S : Nat) (cs : List Coord) : Prop :=
  ∀ (v : BitVec 64) (b : List Blk) (σ : RtState), Spec (Kraken.label! cEntry)
    (fun m ↦ Pre cF rt S σ [(v, 24)] b m ∧ (reg m .rdi = v ∧ VecR m.dmem v cs b))
    (fun m m' ↦ Post cF rt S σ b m m' ∧ HoleKept m m')

end

/-! ## The loop -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {bl d : List Blk} {m0 mp : MachineData}
  {st : MachineState} {v : BitVec 64} {cs : List Coord}

/-- The elements' buffer. -/
abbrev pOf (m0 : MachineData) (v : BitVec 64) : BitVec 64 := bufOf m0.dmem v

/-- **After the loop**, at `29`: only the buffer is left. -/
def LoopDone (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (v : BitVec 64)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 29) ∧ ∃ d, bl = d ++ vecBuf m0.dmem 32 v ∧ Tail cF rt S σ bl m0 mp d st ∧
    st.data.regs.get64 .rbx = pOf m0 v ∧ st.data.regs.get64 .r14 = v

/-- **In the loop**, at the element at `e`, the blocks `d` given back: `n` elements follow it. -/
structure LoopAt (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (v : BitVec 64)
    (d : List Blk) (e : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  tail : Tail cF rt S σ bl m0 mp d st
  rbx : st.data.regs.get64 .rbx = pOf m0 v
  r14 : st.data.regs.get64 .r14 = v
  r15 : st.data.regs.get64 .r15 = e + BitVec.ofNat 64 40
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 n

/-- **An element of the buffer**: its 32 bytes at `e` are in the buffer, the last block, which is none of `d`. -/
structure ElemAt (bl : List Blk) (m0 : MachineData) (v : BitVec 64) (d : List Blk) (e : BitVec 64) : Prop where
  mem : (pOf m0 v, 32 * fieldOf m0.dmem v 0) ∈ bl
  not : (pOf m0 v, 32 * fieldOf m0.dmem v 0) ∉ d
  within : Within e 32 (pOf m0 v) (32 * fieldOf m0.dmem v 0)

/-- `LoopAt` in a state with the same callee-saved registers. -/
theorem LoopAt.of {d d' : List Blk} {e : BitVec 64} {n : Nat} {st' : MachineState}
    (I : LoopAt rt S σ bl m0 mp v d e n st) (B : Tail cF rt S σ bl m0 mp d' st')
    (h : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) :
    LoopAt rt S σ bl m0 mp v d' e n st' :=
  ⟨B, (h _ rfl).trans I.rbx, (h _ rfl).trans I.r14, (h _ rfl).trans I.r15, (h _ rfl).trans I.r13⟩

section
variable (hp : Placed cCode k) (hdk : DfKept) (V : Pre cF rt S σ [(v, 24)] bl m0) (P : Pushed cF rt S σ m0 mp)
include hp hdk V P

/-- **The move on** (`18`): to the next element (`23`), or to the end (`29`) after the last. -/
theorem next_spec {R : MachineState → Prop} {e : BitVec 64} {n : Nat} (I : LoopAt rt S σ bl m0 mp v d e n st)
    (hn : n < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 18))
    (c0 : n = 0 → ∀ st', Tail cF rt S σ bl m0 mp d st' → st'.data.regs.get64 .rbx = pOf m0 v →
      st'.data.regs.get64 .r14 = v → st'.pc = Host.addrOf (k + 29) → Eventually (step1 Host.exe) R st')
    (c1 : 0 < n → ∀ st', LoopAt rt S σ bl m0 mp v d (off e 32) (n - 1) st' → st'.pc = Host.addrOf (k + 23) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hlen, -, -, -, l29, -, -, -, -, -, -, hnext, -⟩ := cBlocks
  obtain ⟨S', x, hx, rfl, hmem, hsame, h13', h15'⟩ := hnext
  have hm := match_n I.tail 0
  refine I.tail.test hdk (seg_in hp (by omega) (by decide)) hx (nEnv_wf V (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st6 B6 hm6 _ hpc6 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r14], st6.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm6 hsame hr
  have hcond : (SBool.not (.cmp .addC .W64 (.lit 18446744073709551615) (.reg .r13))).eval (nEnv m0 st.data 0) =
      !decide (0 < n) := by
    show (!CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (st.data.regs.get64 .r13)) = _
    rw [I.r13, carry_dec hn]
  rw [hcond] at hpc6
  by_cases h0 : 0 < n
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc6
    refine c1 h0 st6 ⟨B6, (kp .rbx (by simp)).trans I.rbx, (kp .r14 (by simp)).trans I.r14, ?_, ?_⟩
      (hpc6.trans (by rw [seg_len (by omega)]))
    · refine (hm6.regs _ _ h15').trans ?_
      show BitVec.ofNat 64 32 + st.data.regs.get64 .r15 = _
      rw [I.r15]; exact step32 e
    · refine (hm6.regs _ _ h13').trans ?_
      show BitVec.ofNat 64 18446744073709551615 + st.data.regs.get64 .r13 = _
      rw [I.r13, BitVec.add_comm]; exact dec_ofNat h0
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte] at hpc6
    exact c0 (by omega) st6 B6 ((kp .rbx (by simp)).trans I.rbx) ((kp .r14 (by simp)).trans I.r14)
      (hpc6.trans (hp.label l29))

omit hp hdk in
/-- The environment of an element. -/
theorem elem_wf (B : Tail cF rt S σ bl m0 mp d st) {e : BitVec 64} (E : ElemAt bl m0 v d e) (ret : BitVec 64) :
    (FE cF m0 st.data [(e, 32)] ret).WF :=
  wf1 ⟨V.frm_mapped (B.kept P), V.frm_noWrap⟩ (V.area_blk (B.kept P) E.mem E.not E.within (Nat.succ_pos _))

omit hp hdk V P in
theorem elem_match (B : Tail cF rt S σ bl m0 mp d st) {e : BitVec 64}
    (h : st.data.regs.get64 .r15 = e + BitVec.ofNat 64 40) (ret : BitVec 64) :
    Match (FE cF m0 st.data [(e, 32)] ret) lS st.data :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨B.rsp.trans frm8.symm, h, trivial⟩ trivial trivial trivial

/-- **The test of the element's tag** (`23`): below `6` on to the move (`18`), else to the call (`26`). -/
theorem tag_spec {R : MachineState → Prop} {e : BitVec 64} {n : Nat} (I : LoopAt rt S σ bl m0 mp v d e n st)
    (E : ElemAt bl m0 v d e) (hpc : st.pc = Host.addrOf (k + 23))
    (c0 : wordOf m0.dmem e 4 < 6 → ∀ st', LoopAt rt S σ bl m0 mp v d e n st' → st'.pc = Host.addrOf (k + 18) →
      Eventually (step1 Host.exe) R st')
    (c1 : 6 ≤ wordOf m0.dmem e 4 → ∀ st', LoopAt rt S σ bl m0 mp v d e n st' → st'.pc = Host.addrOf (k + 26) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hlen, -, l18, -, -, -, -, -, htest, -⟩ := cBlocks
  obtain ⟨S1, x1, hx1, rfl, hmem1, hsame1⟩ := htest
  have hm := elem_match I.tail I.r15 0
  have hW4 : Within e 4 (pOf m0 v) (32 * fieldOf m0.dmem v 0) := by
    have := E.within
    unfold Within at this ⊢; omega
  have htag : (SBool.cmp .ult .W32 (.load 1 0 4) (.lit 6)).eval (FE cF m0 st.data [(e, 32)] 0) =
      decide (wordOf m0.dmem e 4 < 6) := by
    have hl : (FE cF m0 st.data [(e, 32)] 0).load 1 0 4 = BitVec.ofNat 64 (wordOf m0.dmem e 4) := by
      rw [load_rest (r := 0) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        I.tail.wordOf_blk V P E.mem E.not hW4]
    show CmpOp.apply .ult .W32 ((FE cF m0 st.data [(e, 32)] 0).load 1 0 4) (BitVec.ofNat 64 6) = _
    rw [hl, lt6 (by rw [ProverX64V3Clmul.Shim.wordOf_four]; exact Nat.mod_lt _ (by decide))]
  refine I.tail.test hdk (seg_in hp (by omega) (by decide)) hx1 (elem_wf V P I.tail E 0) hm rfl hmem1
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have I1 := I.of B1 fun r hr ↦ kept_of_same hm hm1 hsame1 (mem_sRegs hr)
  rw [htag] at hpc1
  by_cases ht : wordOf m0.dmem e 4 < 6
  · simp only [ht, decide_true, ↓reduceIte] at hpc1
    exact c0 ht st1 I1 (hpc1.trans (hp.label l18))
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact c1 (Nat.not_lt.mp ht) st1 I1 (hpc1.trans (by rw [seg_len (by omega)]))

/-- **The call on a `sum`'s `Vec`** (`26`) and the jump to the move (`18`): its blocks `b1` given back. -/
theorem call_spec {R : MachineState → Prop} {e : BitVec 64} {n : Nat} {b1 r : List Blk} {cs' : List Coord}
    (I : LoopAt rt S σ bl m0 mp v d e n st) (E : ElemAt bl m0 v (d ++ b1) e) (hS : 64 ≤ S)
    (hcallee : CallSpec rt (S - 64) cs') (hR : VecR m0.dmem (off e 8) cs' b1) (hpfx : d ++ b1 ++ r <+: bl)
    (hpc : st.pc = Host.addrOf (k + 26))
    (cont : ∀ st', LoopAt rt S σ bl m0 mp v (d ++ b1) e n st' → st'.pc = Host.addrOf (k + 18) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hlen, -, l18, -, -, -, -, -, -, hcall, hjmp, -⟩ := cBlocks
  have hBd : (pOf m0 v, 32 * fieldOf m0.dmem v 0) ∉ d := fun h ↦ E.not (List.mem_append_left _ h)
  have E0 : ElemAt bl m0 v d e := ⟨E.mem, hBd, E.within⟩
  have hnB := (V.blk E.mem).2.2
  have hWv : Within (off e 8) 24 (pOf m0 v) (32 * fieldOf m0.dmem v 0) :=
    (within_add (E.within.noWrap hnB) (o := 8) (n := 24) (by decide) (by decide)).trans E.within
  have hga : GotApart (off e 8) 24 := gotApart_within hWv hnB
    (V.pre.2.2.2.2.1.2.1 (pOf m0 v, 32 * fieldOf m0.dmem v 0) (V.live _ E.mem))
  obtain ⟨S2, x2, hx2, rfl, ⟨hmem2, hrsp2, hkeep2⟩, hrdi2⟩ := hcall
  refine I.tail.callDropIn V P hdk (Fc := cF) (Sc := S - 64) (by show S - 64 + 56 + 8 ≤ S; omega) V.ok
    (objsC := [(off e 8, 24)]) (dsC := b1) (hcallee _ b1)
    (fun o ho ↦ ?_) (List.pairwise_singleton _ _) (seg_in hp (by omega) (by decide)) hx2 (elem_wf V P I.tail E0 _) rfl
    (elem_match I.tail I.r15 _) rfl rfl hmem2 hrsp2 hkeep2 hpc hpfx (fun m hm2 hs ↦ ⟨?_, ?_⟩) fun st3 B3 hpc3 hsv3 _ ↦
        ?_
  · rw [List.mem_singleton] at ho
    subst ho
    exact ⟨hWv.noWrap hnB, hga, fun j hj ↦
      .inr ⟨(pOf m0 v, 32 * fieldOf m0.dmem v 0), E.mem, E.not, hWv.inRange hnB hj⟩⟩
  · refine (hm2.regs _ _ hrdi2).trans ?_
    show e + BitVec.ofInt 64 8 = e + BitVec.ofNat 64 8
    exact congrArg _ (by decide)
  · refine hR.congr (fun j hj ↦ pushed_blk V P I.tail hs E.mem hBd (hWv.inRange hnB hj)) fun b hb j hj ↦ ?_
    exact pushed_blk V P I.tail hs (hpfx.subset (List.mem_append_left _ (List.mem_append_right _ hb)))
      (notin_of_pfx ((List.prefix_append _ _).trans hpfx) V.nodup hb) (NativeRustcX64.inRange_lt hj)
  · obtain ⟨S4, x4, hx4, rfl, hmem4, hsame4⟩ := hjmp
    have hm3 := match_n B3 0
    refine B3.jump hdk (seg_in hp (by omega) (by decide)) hx4 (nEnv_wf V (B3.kept P) 0) hm3 rfl hmem4
      (hsame4 .rsp (by simp)) (hpc3.trans (by rw [seg_len (by omega)])) fun st4 B4 hm4 _ hpc4 ↦ ?_
    exact cont st4 (I.of B4 fun r hr ↦ (kept_of_same hm3 hm4 hsame4 (mem_sRegs hr)).trans (hsv3 r hr))
      (hpc4.trans (hp.label l18))

/-- **The loop over the elements** `rest`, from the one at `32 i`: their blocks `kr` given back. Each `sum` among them
has a call (`hrec`), with 64 bytes less of stack. -/
theorem loop_spec (hle : cs.length ≤ fieldOf m0.dmem v 0) :
    ∀ (rest : List Coord) (i : Nat) (d kr : List Blk) (st : MachineState), rest ≠ [] → i + rest.length = cs.length →
    (∀ cs', Coord.sum cs' ∈ rest → 64 ≤ S ∧ CallSpec rt (S - 64) cs') →
    bl = d ++ (kr ++ vecBuf m0.dmem 32 v) → CoordsR m0.dmem (off (pOf m0 v) (32 * i)) rest kr →
    LoopAt rt S σ bl m0 mp v d (off (pOf m0 v) (32 * i)) (rest.length - 1) st → st.pc = Host.addrOf (k + 23) →
    Eventually (step1 Host.exe) (LoopDone k rt S σ bl m0 mp v) st := by
  have hcs : cs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hle (fieldOf_lt _ _ _)
  intro rest
  induction rest with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c rest ih =>
  intro i d kr st _ hi hrec hbl hR I hpc
  simp only [List.length_cons, Nat.add_sub_cancel] at hi I
  simp only [CoordsR] at hR
  obtain ⟨b1, b2, rfl, hc, hrest⟩ := hR
  have hvb : vecBuf m0.dmem 32 v = [(pOf m0 v, 32 * fieldOf m0.dmem v 0)] := ite_eq_right (by omega)
  have hpfx : (d ++ b1) ++ (b2 ++ [(pOf m0 v, 32 * fieldOf m0.dmem v 0)]) <+: bl := by
    rw [hbl, hvb]; simp only [List.append_assoc]; exact List.prefix_refl _
  have hB : (pOf m0 v, 32 * fieldOf m0.dmem v 0) ∈ bl := hpfx.subset (by simp)
  have E : ElemAt bl m0 v (d ++ b1) (off (pOf m0 v) (32 * i)) :=
    ⟨hB, notin_of_pfx hpfx V.nodup (by simp), within_add (V.blk hB).2.2 (by omega) (by decide)⟩
  -- the move on, from the element done
  have next : ∀ st5, LoopAt rt S σ bl m0 mp v (d ++ b1) (off (pOf m0 v) (32 * i)) rest.length st5 →
      st5.pc = Host.addrOf (k + 18) → Eventually (step1 Host.exe) (LoopDone k rt S σ bl m0 mp v) st5 := by
    intro st5 I5 hpc5
    refine next_spec hp hdk V P I5 (by omega) hpc5 (fun h0 st6 B6 hbx h14 hpc6 ↦ ?_) fun h0 st6 I6 hpc6 ↦ ?_
    · rw [List.length_eq_zero_iff.mp h0] at hrest
      simp only [CoordsR] at hrest
      subst hrest
      exact .done _ ⟨hpc6, d ++ b1, by rw [hbl]; simp, B6, hbx, h14⟩
    · have he : off (pOf m0 v) (32 * (i + 1)) = off (off (pOf m0 v) (32 * i)) 32 := by
        rw [off, off, off, add_add_ofNat]; rfl
      exact ih (i + 1) (d ++ b1) b2 st6 (fun h ↦ by rw [h] at h0; exact absurd h0 (Nat.lt_irrefl _)) (by omega)
        (fun cs' h ↦ hrec cs' (List.mem_cons_of_mem _ h)) (by rw [hbl]; simp) (by rw [he]; exact hrest)
        (by rw [he]; exact I6) hpc6
  refine tag_spec hp hdk V P I ⟨hB, fun h ↦ E.not (List.mem_append_left _ h), E.within⟩ hpc (fun ht st1 I1 hpc1 ↦ ?_)
    fun ht st1 I1 hpc1 ↦ ?_
  · have hb1 : b1 = [] := by
      cases c with
      | sum cs' => exact absurd ht (Nat.not_lt.mpr (coordR_sum.mp hc).1)
      | _ => simp only [CoordR] at hc; exact hc.2
    exact next st1 (by rw [hb1, List.append_nil]; exact I1) hpc1
  · obtain ⟨cs', rfl⟩ : ∃ cs', c = .sum cs' := by
      cases c with
      | sum cs' => exact ⟨cs', rfl⟩
      | _ => simp only [CoordR] at hc; exact absurd hc.1 (Nat.not_lt.mpr ht)
    obtain ⟨hS, hcallee⟩ := hrec cs' List.mem_cons_self
    exact call_spec hp hdk V P I1 E hS hcallee (coordR_sum.mp hc).2 hpfx hpc1 next

/-- **The loop's start** (`13`), with an element. -/
theorem setup_spec {R : MachineState → Prop} {n : Nat} (B : Tail cF rt S σ bl m0 mp d st)
    (hbx : st.data.regs.get64 .rbx = pOf m0 v) (h14 : st.data.regs.get64 .r14 = v)
    (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n) (hn : 0 < n) (hpc : st.pc = Host.addrOf (k + 13))
    (cont : ∀ st', LoopAt rt S σ bl m0 mp v d (pOf m0 v) (n - 1) st' → st'.pc = Host.addrOf (k + 23) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hlen, -, -, l23, -, -, -, hset, -⟩ := cBlocks
  obtain ⟨S2, x2, hx2, rfl, hmem2, hsame2, h132, h152⟩ := hset
  have hm := match_n B 0
  refine B.jump hdk (seg_in hp (by omega) (by decide)) hx2 (nEnv_wf V (B.kept P) 0) hm rfl hmem2
    (hsame2 .rsp (by simp)) hpc fun st2 B2 hm2 _ hpc2 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r14], st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    kept_of_same hm hm2 hsame2 hr
  refine cont st2 ⟨B2, (kp .rbx (by simp)).trans hbx, (kp .r14 (by simp)).trans h14, ?_, ?_⟩ (hpc2.trans (hp.label l23))
  · refine (hm2.regs _ _ h152).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hbx]
  · refine (hm2.regs _ _ h132).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hbp]
    exact dec_ofNat hn

/-- **The buffer** (`29`): a tail call of `free`, or the return. -/
theorem end_spec (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hst : LoopDone k rt S σ bl m0 mp v st) :
    Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, -, l41, -, -, -, -, -, -, htest, hfr, hret⟩ := cBlocks
  obtain ⟨hpc, d, hbl, B, hbx, h14⟩ := hst
  have ho : (v, 24) ∈ [((v, 24) : Blk)] := List.mem_singleton_self _
  obtain ⟨S1, x1, hx1, rfl, hmem1, hsame1⟩ := htest
  have hm := match_o V P B (o := (v, 24)) h14 0
  have hl := load_o V P B ho (k := 0) (show 0 + 8 ≤ 24 by decide) 0
  refine B.test hdk (seg_in hp (by omega) (by decide)) hx1 (oEnv_wf V (B.kept P) ho (Nat.succ_pos _) 0) hm rfl hmem1
    (hsame1 .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r14], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    kept_of_same hm hm1 hsame1 hr
  have h141 := (kp .r14 (by simp)).trans h14
  rw [cz_eval hl (wordOf8_lt _ _)] at hpc1
  have hf : wordOf m0.dmem (v + BitVec.ofNat 64 0) 8 = fieldOf m0.dmem v 0 := rfl
  dsimp only at hpc1
  rw [hf] at hpc1
  by_cases h0 : fieldOf m0.dmem v 0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    obtain ⟨S2, x2, hx2, rfl, hmem2, hrsp2, hsv2⟩ := hret
    have hd : d = bl := by rw [hbl, vecBuf, ite_eq_left h0, List.append_nil]
    rw [hd] at B1
    exact ret_done V P hdk B1 (rest := [(v, 24), (gotAddr "free", 8)]) (seg_in hp (by omega) (by decide)) hx2
      (oEnv_wf V (B1.kept P) ho (Nat.succ_pos _) 0) (match_o V P B1 (o := (v, 24)) h141 0) hmem2 hrsp2 hsv2 cover
      (hpc1.trans (hp.label l41))
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [seg_len (by omega)] at hpc1
    obtain ⟨S2, x2, hx2, rfl, ⟨hmem2, hrsp2, hsv2⟩, hrdi2⟩ := hfr
    exact free_done V P hdk hSf hfree (b := (pOf m0 v, 32 * fieldOf m0.dmem v 0))
      (by rw [hbl, vecBuf, ite_eq_right h0]) B1 (rest := [(v, 24), (gotAddr "free", 8)])
      (seg_in hp (by omega) (by decide)) hx2 (oEnv_wf V (B1.kept P) ho (Nat.succ_pos _) 0)
      (match_o V P B1 (o := (v, 24)) h141 0) hmem2 hrsp2 hsv2 cover hrdi2 ((kp .rbx (by simp)).trans hbx) hpc1

end

/-! ## The function -/

/-- **The prologue** (`0`), then the test of the length. -/
theorem entry_spec (hp : Placed cCode k) (hdk : DfKept) (V : Pre cF rt S σ [(reg m0 .rdi, 24)] bl m0) {n : Nat}
    (hn : fieldOf m0.dmem (reg m0 .rdi) 2 = n) {R : MachineState → Prop}
    (cont : ∀ st, Pushed cF rt S σ m0 st.data → Tail cF rt S σ bl m0 st.data [] st →
      st.data.regs.get64 .rbx = pOf m0 (reg m0 .rdi) → st.data.regs.get64 .r14 = reg m0 .rdi →
      st.data.regs.get64 .rbp = BitVec.ofNat 64 n → st.pc = Host.addrOf (k + if n = 0 then 29 else 13) →
      Eventually (step1 Host.exe) R st) : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hlen, -, -, -, l29, -, hent, -⟩ := cBlocks
  have ho : (reg m0 .rdi, 24) ∈ [((reg m0 .rdi, 24) : Blk)] := List.mem_singleton_self _
  have hk0 : Left σ bl [] m0 m0.dmem := Left.of_kept fun _ h ↦ h
  have hwf : (FE cF m0 m0 [(reg m0 .rdi, 24)] 0).WF :=
    wf1 ⟨V.frm_mapped (st := ⟨m0, 0⟩) hk0, V.frm_noWrap⟩
      (V.area_obj (st := ⟨m0, 0⟩) hk0 ho within_self (Nat.succ_pos _))
  have hm0 : Match (FE cF m0 m0 [(reg m0 .rdi, 24)] 0) (eS 24) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 24)]) (cF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have l8 : (FE cF m0 m0 [(reg m0 .rdi, 24)] 0).load 1 8 8 = pOf m0 (reg m0 .rdi) := load_rest (r := 0) rfl
  have l16 : (FE cF m0 m0 [(reg m0 .rdi, 24)] 0).load 1 16 8 = BitVec.ofNat 64 n := by
    rw [← hn]; exact load_rest (r := 0) rfl
  obtain ⟨S1, x1, hx1, rfl, ⟨hfind, hwr, hrsp1⟩, h141, hbx1, hbp1⟩ := hent
  refine df_then hdk (exec_at (R := fun st ↦ Match (FE cF m0 m0 [(reg m0 .rdi, 24)] 0) S1 st.data ∧
      PcOk (FE cF m0 m0 [(reg m0 .rdi, 24)] 0) (.cond (tz 16) ProverX64V3Clmul.Bus.LeafCoordVec3.label_5)
        (Host.addrOf (k + 0 + (seg cCode 0 13).length)) st)
    (seg_in hp (by omega) (by decide)) hx1 hwf (fun _ h ↦ by cases h) rfl hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  refine cont st1 P ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
    ((hm1.regs _ _ hbx1).trans l8) ((hm1.regs _ _ h141).trans (BitVec.add_zero _)) ((hm1.regs _ _ hbp1).trans l16) ?_
  simp only [PcOk] at hpc1
  rw [tz_eval l16 (by rw [← hn]; exact fieldOf_lt _ _ _), seg_len (by omega)] at hpc1
  by_cases h0 : n = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1 ⊢
    exact hpc1.trans (hp.label l29)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
    exact hpc1

/-- **The loop, then the buffer**, from the test of the length. -/
theorem body_spec (hp : Placed cCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hrec : ∀ cs', Coord.sum cs' ∈ cs → 64 ≤ S ∧ CallSpec rt (S - 64) cs') (V : Pre cF rt S σ [(v, 24)] bl m0)
    (P : Pushed cF rt S σ m0 mp) (B : Tail cF rt S σ bl m0 mp [] st) (hbx : st.data.regs.get64 .rbx = pOf m0 v)
    (h14 : st.data.regs.get64 .r14 = v) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 cs.length)
    (hR : VecR m0.dmem v cs bl) (hpc : st.pc = Host.addrOf (k + if cs.length = 0 then 29 else 13)) :
    Eventually (step1 Host.exe) (Done cF rt S σ bl m0) st := by
  obtain ⟨-, hle, kids, hbl, hC⟩ := hR
  by_cases h0 : cs.length = 0
  · -- no element
    rw [ite_eq_left h0] at hpc
    have hk : kids = [] := by rw [List.length_eq_zero_iff.mp h0] at hC; simpa only [CoordsR] using hC
    exact end_spec hp hdk V P hfree hSf ⟨hpc, [], by rw [hbl, hk], B, hbx, h14⟩
  · rw [ite_eq_right h0] at hpc
    have e0 := off_zero (pOf m0 v)
    refine setup_spec hp hdk V P B hbx h14 hbp (Nat.pos_of_ne_zero h0) hpc fun st2 I2 hpc2 ↦ ?_
    exact Eventually.bind (loop_spec hp hdk V P hle cs 0 [] kids st2 (fun h ↦ h0 (List.length_eq_zero_iff.mpr h))
      (Nat.zero_add _) hrec (by rw [List.nil_append]; exact hbl) (by rw [e0]; exact hC) (by rw [e0]; exact I2) hpc2)
      fun st3 h3 ↦ end_spec hp hdk V P hfree hSf h3

/-- **`drop_glue::<Vec<Coord>>`** with a call for each `sum` among its elements. -/
theorem coordsDrop_step (hp : Placed cCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hrec : ∀ cs', Coord.sum cs' ∈ cs → 64 ≤ S ∧ CallSpec rt (S - 64) cs') : CallSpec rt S cs := by
  intro v bl σ m0 ⟨V, hdi, hR⟩
  have hl : Kraken.label! cEntry = Host.addrOf k := hp.label (j := 0) cBlocks.2.1
  rw [hl]
  subst hdi
  have hD : Eventually (step1 Host.exe) (Done cF rt S σ bl m0) ⟨m0, Host.addrOf k⟩ :=
    entry_spec hp hdk V hR.1 fun st1 P B1 hbx h14 hbp hpc1 ↦
      body_spec hp hdk hfree hSf hrec V P B1 hbx h14 hbp hR hpc1
  exact hD.mono fun st hd ↦ ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- **`drop_glue::<Vec<Coord>>`** for coordinates of height at most `n`, with `Sf + 64 n` bytes for its calls. -/
theorem coordsDrop_done (hp : Placed cCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) :
    ∀ (n : Nat) (cs : List Coord), coordsHeight cs ≤ n → ∀ S, Sf + 64 * n ≤ S → CallSpec rt S cs := by
  have mem : ∀ {c : Coord} {cs : List Coord}, c ∈ cs → coordHeight c ≤ coordsHeight cs := by
    intro c cs
    induction cs with
    | nil => intro h; cases h
    | cons c' cs ih =>
      intro h
      simp only [coordsHeight]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)
  intro n
  induction n with
  | zero =>
    intro cs h S hS
    refine coordsDrop_step hp hdk hfree (by omega) fun cs' hc ↦ ?_
    have := (mem hc).trans h
    simp only [coordHeight] at this
    omega
  | succ n ih =>
    intro cs h S hS
    refine coordsDrop_step hp hdk hfree (by omega) fun cs' hc ↦ ⟨by omega, ih cs' ?_ (S - 64) (by omega)⟩
    have := (mem hc).trans h
    simp only [coordHeight] at this
    omega

end

#guard_axioms coordsDrop_done

end ProverX64V3Clmul.DropGlue.Layout
