module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Lemmas
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Env
public import ProverAsm.Runtime.X64.Reserve
public import Elf.X64.Sym.Cfg.Acc

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the frame's words across the steps

- `not_fw`: a frame word `fwFree` misses is none of the handler's writes (`fw`), so `Mid` keeps it
  from the entry (`mid_word`);
- `frame_word`: a run in `FrOff c L` keeps a frame word `L` avoids;
- `match_word`: a word a walk's leaf wrote in the frame;
- `out_ok`: a result in the frame at a call from RSP `R - 8` (`OutOk`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- The word of `n` bytes at `R + o` misses `fwOffs`' ranges. -/
def fwFree (o n : Nat) : Bool := fwOffs.all fun q ↦ decide (q.1 + q.2 ≤ o) || decide (o + n ≤ q.1)

end

public section

variable [Host] {ρ : RunCfg} {c : OpCtx}

omit [Host] in
/-- **A frame word `fwFree` misses** is none of `fw`'s bytes. -/
theorem not_fw [Kraken.Labels] (H : OpPre c) {o n : Nat} (hon : o + n ≤ 2800) (hn : 0 < n)
    (hf : fwFree o n = true) {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) n p) :
    ¬ fw c p := by
  have hp' := (inRange_R H hon hn).1 hp
  obtain ⟨hS, htop, e8⟩ := nums H
  rintro (h | ⟨q, hq, h⟩)
  · rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)] at h
    omega
  · have hb : ∀ q ∈ fwOffs, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide
    have h' := (inRange_R H (hb q hq).2 (hb q hq).1).1 h
    have := List.all_eq_true.mp hf q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

variable {la : BitVec 64} {hk : VecHdr} {s : SegMem GPow} {m d : MachineData}

/-- **A frame word outside `fw` at the entry** holds between the pieces (`Mid`). -/
theorem mid_word (H : OpPre c) (M : Mid c la hk s m) {o n v : Nat} (hon : o + n ≤ 2800)
    (hn : 0 < n) (hf : fwFree o n = true) (hw : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have hin : InRange (c.R + BitVec.ofNat 64 o) n (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRange_off0 hi
    exact M.keep _ ((Arith.frame_range H.toHFrame hn hon).2.2 _ hin) (not_fw H hon hn hf hin)

/-- **A run in `FrOff c L` keeps a frame word `L` avoids.** -/
theorem frame_word (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) {L : List (Nat × Nat)}
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m d)
    {o n v : Nat} (hon : o + n ≤ 2800) (hn : 0 < n) (hA : avoids L o n = true)
    (hw : WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v) : WordAt d.dmem (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have hin : InRange (c.R + BitVec.ofNat 64 o) n (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRange_off0 hi
    have hF' := (Arith.frame_range H.toHFrame hn hon).2.2 _ hin
    exact hf.get_eq (hF.notOwned _ ⟨_, List.mem_singleton_self _, hF'⟩) (fr_avoid H hon hn hA hin) id
      (mapped_byte hF.mapped hF')

omit [Host] in
/-- `R - 8` plus `o + 8` is `R + o`. -/
theorem frame_addr (R : BitVec 64) (o : Nat) :
    R - 8#64 + BitVec.ofNat 64 (o + 8) = R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc]
  show R - 8#64 + 8#64 + BitVec.ofNat 64 o = _
  rw [BitVec.sub_add_cancel]

/-- **A word a walk's leaf wrote** in the frame (region `0`, from `R - 8`): at `R + o`. -/
theorem match_word {env : Env} {S : SState} (hm : Match env S d) {R : BitVec 64}
    (hb0 : env.regions[0]? = some (R - 8#64, 2808)) {o : Nat} (ho : o + 16 ≤ 2808) {e : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (e, i)) :
    WordAt d.dmem (R + BitVec.ofNat 64 o) 8 (e.eval env).toNat := by
  have hB := hm.bytesAt_write hb0 (o := o + 8) (n := 8) (by omega) hw
  rw [frame_addr] at hB
  exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hB i (by simpa using hi)
    simpa using this

/-- **A result in the frame** at `R + o`, at a call from RSP `R - 8` with memory kept from `m`
(the frame `FrameOk` there): `OutOk`. -/
theorem out_ok (H : OpPre c) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hk : Kept m.dmem d.dmem)
    (hr : rspOf d = c.R - 8#64) {o n : Nat} (hon : o + n ≤ 2800) (hn : 0 < n) :
    OutOk σ1 d c.S (c.R + BitVec.ofNat 64 o) n := by
  obtain ⟨hnw, he, hin⟩ := Arith.frame_range H.toHFrame hn hon
  obtain ⟨hS, htop, e8⟩ := nums H
  refine ⟨fun i hi ↦ hk _ (mapped_byte hF.mapped (hin _ (inRange_off0 hi))), hnw,
    fun p ⟨r, hr', hp⟩ ↦ ?_, fun l hl i hi hp ↦ hF.got l hl i hi (hin _ hp), ?_⟩
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact hF.notOwned p ⟨_, List.mem_singleton_self _, hin p hp⟩
  · unfold Apart
    rw [hr, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8, he]
    omega

/-- **`keccak_steps`' bytes are data memory** between the pieces. -/
theorem lanes_mapped {ks : Array KeccakState} (P : LanesPre c la hk ks) (M : Mid c la hk s m)
    {p : BitVec 64} (hp : InRange la 24 p ∨ InRegions (hk.block WalkMem.lanesBytes) p) :
    (m.dmem.get? p).isSome := by
  rw [M.lanes p hp]
  rcases hp with hp | ⟨b, hb, hp⟩
  · exact mapped_byte (hdr_mapped P.hdr) hp
  · exact mapped_byte (P.live b hb).2.1 hp

/-- **A run in `FrOff c L` keeps `keccak_steps`' bytes.** -/
theorem lanes_kept (H : OpPre c) {ks : Array KeccakState} (P : LanesPre c la hk ks)
    (M : Mid c la hk s m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m) {L : List (Nat × Nat)} (hL : fwOk L = true)
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m d) {p : BitVec 64}
    (hp : InRange la 24 p ∨ InRegions (hk.block WalkMem.lanesBytes) p) :
    d.dmem.get? p = m.dmem.get? p :=
  hf.get_eq (lanes_not_own H P hs0 hp) (fr_lanes H P hL hp) id (lanes_mapped P M hp)

/-- `call_leafS` for a contract `ρ.SpecStop`, its pre- and postcondition read off the contract. -/
theorem call_leafSOS {env : Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i)) (hspec : ρ.SpecStop (Kraken.label! l) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually ρ.tr R st')
    (hstop : ∀ st', ρ.Stp st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R st :=
  NativeRustcX64.Sym.Cfg.call_leafSR (P := P) (Q := Q) (Stp := ρ.Stp) hpc hspec hP cont hstop

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
