module

public import ProverAsm.Bus.X64.Products.Push.Cuts
public import ProverAsm.Bus.X64.Products.Kit.Transcript
import ProverAsm.Bus.X64.Products.Push.Walks
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Commit.X64.LeafHash.Digest
import NativeRustcProverX64.Transcript.Proof.SampleInv
import NativeProver.Transcript.Bytes
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# An inlined `ps.add_scalar(x)` of `prove_products_with` (x86-64)

`site_step`: from the count's load of one of the eight copies (`Place.ok`), with the `ProverState` of a transcript with no challenge waiting, the run comes to the directive after the copy with the sponge that observed `x`
and the 24 bytes of `x` after the proof, or the growth of the proof was refused. `Sent` is what it leaves.

The proof goes backwards: `head_step` from the 24 bytes' store, `res_step` from the return of `do_reserve_and_handle`, `lane_step` from the lanes' store, `dup_step` from the return of `duplex`.
-/

namespace ProverAsm.Bus.X64.Products.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap ProverStateAt BytesVecAt duplexStack DuplexSpec rcAddr rcSize RcAt duplexed FsAt psSize reserveSym duplexSym)
open ProverAsm.Statement.Transcript (observed stateSize)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverAsm.Transcript.X64Tier (fsAt_stored_at load_count shl_two observed_duplexed)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- The value of a ghost of a place, or of a literal. -/
def val (v : Nat → BitVec 64) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .var i => v i
  | _ => 0

/-- **The limbs of `x`** are the place's. -/
def LimbsOf (p : Place) (v : Nat → BitVec 64) (x : E) : Prop := ∀ i < 3, ∀ t < 8, Sym.byteOf (val v (p.limb.getD i (.lit 0))) t = x.toBytes.getD (8 * i + t) 0

/-- **The words of the frame that the place reads**: the `ProverState`'s address and the limbs that are in the frame. -/
structure Words (p : Place) (v : Nat → BitVec 64) (m0 : MachineData) (ps : BitVec 64) (d : DataMem) : Prop where
  state : ByteWord d (gf m0 64) 8 ps
  ws : ∀ w ∈ p.ws, ByteWord d (gf m0 w.1) 8 (val v w.2)

/-- The registers of a list have its values. -/
def RegsOk (v : Nat → BitVec 64) (l : List (Reg64 × Sym)) (m : MachineData) : Prop := ∀ r ∈ l, reg m r.1 = val v r.2

/-- **What a stretch of the copy leaves alone** from `s` to `t`: the frame outside `L`, the held blocks `own`, the regions `rw` outside the `ProverState`. -/
structure Since (m0 : MachineData) (rw : List (BitVec 64 × Nat)) (ps : BitVec 64) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop where
  frame : FrSame m0 L d d'
  blocks : OwnSame own d d'
  written : ∀ q, InRegions rw q → ¬ InRange ps psSize q → d'.get? q = d.get? q

/-- The ghosts of a place: the `ProverState`, the 24 bytes after the proof's, the place's own, the proof's buffer and its length. -/
def ghost (m0 : MachineData) (ps : BitVec 64) (v : Nat → BitVec 64) (pt ln : BitVec 64) : Nat → BitVec 64 :=
  ghosts m0 [ps, pt + ln, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28, v 29, pt, ln]

end

public section

theorem Since.trans {m0 : MachineData} {rw own : List (BitVec 64 × Nat)} {ps : BitVec 64} {L : List (Nat × Nat)} {d d' d'' : DataMem} (h : Since m0 rw ps L own d d') (h' : Since m0 rw ps L own d' d'') :
    Since m0 rw ps L own d d'' :=
  ⟨fun i hi hr ↦ (h'.frame i hi hr).trans (h.frame i hi hr), h.blocks.trans h'.blocks, fun q hq hn ↦ (h'.written q hq hn).trans (h.written q hq hn)⟩

/-- `FrSame` with more ranges. -/
theorem frSame_sub {m0 : MachineData} {L L' : List (Nat × Nat)} {d d' : DataMem} (h : FrSame m0 L d d') (hs : ∀ r ∈ L, r.2 = 0 ∨ r ∈ L') : FrSame m0 L' d d' := fun i hi hr ↦
  h i hi fun r hr' ↦ (hs r hr').elim (fun h0 ↦ .inr (by omega)) fun hm ↦ hr r hm

theorem Since.sub {m0 : MachineData} {rw own own' : List (BitVec 64 × Nat)} {ps : BitVec 64} {L L' : List (Nat × Nat)} {d d' : DataMem} (h : Since m0 rw ps L own d d') (hs : ∀ r ∈ L, r.2 = 0 ∨ r ∈ L')
    (ho : ∀ b ∈ own', b ∈ own) : Since m0 rw ps L' own' d d' := ⟨frSame_sub h.frame hs, h.blocks.sub ho, h.written⟩

theorem ghost_val {m0 : MachineData} {ps pt ln : BitVec 64} {v : Nat → BitVec 64} [Kraken.Labels] {E : Env} (hE : E.vars = ghost m0 ps v pt ln) {s : Sym} (hs : plain s = true) : s.eval E = val v s := by
  cases s with
  | lit n => rfl
  | var i =>
    simp only [plain, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hs
    obtain ⟨h1, h2⟩ := hs
    show E.vars i = v i
    rw [hE]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have : j < 10 := by omega
    interval_cases j <;> rfl
  | _ => exact absurd hs (by simp [plain])

theorem ByteWord.keep {m0 : MachineData} {L : List (Nat × Nat)} {d d' : DataMem} {o : Nat} {x : BitVec 64} (h : ByteWord d (gf m0 o) 8 x) (hf : FrSame m0 L d d') (hc : clear L o = true) (ho : o + 8 ≤ 3072) :
    ByteWord d' (gf m0 o) 8 x := fun i hi ↦ (hf.byte hc ho hi).trans (h i hi)

/-! ## The checks, as facts -/

section
variable {p : Place} {c : Nat}

/-- What `shapeOk` says. -/
structure Shape (p : Place) : Prop where
  limb : ∀ i < 3, plain (p.limb.getD i (.lit 0)) = true
  ws : ∀ w ∈ p.ws, plain w.2 = true ∧ w.1 + 8 ≤ 3072 ∧ clear p.dirty w.1 = true
  keep : ∀ r ∈ p.keep, plain r.2 = true ∧ calleeSaved r.1 = true
  dup : calleeSaved p.dup = true
  c64 : clear p.dirty 64 = true
  c592 : clear p.wrH 592 = true
  small : ∀ r ∈ p.dirty, r.2 ≤ 3072
  bounds : ∀ b ∈ p.bounds, b.2 ∈ [16, 32, 64] ∧ b.1 % b.2 = 0 ∧ b.1 < 3072

theorem shape_of (h : p.shapeOk = true) : Shape p := by
  simp only [Place.shapeOk, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨fun i hi ↦ ?_, fun w hw ↦ ⟨(h3 w hw).1.1, (h3 w hw).1.2, (h3 w hw).2⟩, h4, h5, h6, h7, h8, fun b hb ↦ ⟨(h9 b hb).1.1, (h9 b hb).1.2, (h9 b hb).2⟩⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact h2 _ (List.getElem_mem _)

theorem of_argOk {S : SState} {l : List (Reg64 × Sym)} (h : argOk S l = true) {r : Reg64 × Sym} (hr : r ∈ l) : S.reg r.1 = some r.2 := by
  simpa using List.all_eq_true.mp h r hr

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines' : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {ps : BitVec 64} {t : PsArgs} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr} {k : Nat} {p : Place} {v : Nat → BitVec 64} {x : E}

/-- **After the copy**: at its end, the call's state with the proof in `pv'`, the transcript with `x` sent, the registers that the place keeps, the `ProverState`'s address in `out`, that of the proof's `Vec` at 592;
the rest of the frame, the other blocks and the other regions as they were at `d0`. -/
structure Sent (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
    (l1 l2 : List (BitVec 64 × Nat)) (s0 : MachineState) (ps : BitVec 64) (t : PsArgs) (k : Nat) (p : Place) (v : Nat → BitVec 64) (d0 : DataMem) (sp' : Sponge) (bytes' : List UInt8) (st' : MachineState) (σ'' : RtState)
    (pv' : VecHdr) : Prop where
  pc : st'.pc = Host.addrOf (k + p.next)
  reach : Reaches s0 st'
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ pv'.block 1 ++ l2) st'.data
  transcript : TranscriptIn σ'' st'.data.dmem ps t sp' bytes' pv'
  regs : RegsOk v p.keep st'.data
  out : reg st'.data p.out = ps
  words : Words p v m0 ps st'.data.dmem
  vec : ByteWord st'.data.dmem (gf m0 592) 8 (ps + 240#64)
  since : Since m0 rw ps p.dirty (l1 ++ l2) d0 st'.data.dmem

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hsh : Shape p) (hpl : Placed code k)
include H hps hsh

omit [Host] H hps in
theorem Words.keep {L : List (Nat × Nat)} {d d' : DataMem} (h : Words p v m0 ps d) (hf : FrSame m0 L d d') (hL : ∀ r ∈ L, r.2 = 0 ∨ r ∈ p.dirty) : Words p v m0 ps d' :=
  have hf := frSame_sub hf hL
  ⟨ByteWord.keep h.state hf hsh.c64 (by decide), fun w hw ↦ ByteWord.keep (h.ws w hw) hf (hsh.ws w hw).2.2 (hsh.ws w hw).2.1⟩

/-- The regions of a template of the place. -/
abbrev siteRs (m0 : MachineData) (ps : BitVec 64) (rl : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := frameReg m0 :: (ps, psSize) :: rl

/-- **A walk from a template of the place.** `rl`: the regions besides the frame and the `ProverState`. -/
theorem site_walk {i ret : Nat} {rx kp : List (Reg64 × Sym)} {wx : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {g : Nat → BitVec 64} {rl own : List (BitVec 64 × Nat)} {pt ln : BitVec 64}
    (hg : g = ghost m0 ps v pt ln) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (hrs : (p.tmpl i ret rx kp wx rs al).regions g = siteRs m0 ps rl) (hrl : ∀ r ∈ rl, Seen S m0 st.data.dmem r ∧ Apart ps psSize r.1 r.2) (hpw : rl.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hw : Words p v m0 ps st.data.dmem) (hkp : ∀ r ∈ kp, r ∈ p.keep) (hkr : RegsOk v kp st.data)
    (hrx : ∀ r ∈ rx, reg st.data r.1 = r.2.eval ((p.tmpl i ret rx kp wx rs al).envAt k g st.data))
    (hwx : ∀ w ∈ wx, ByteWord st.data.dmem (((p.tmpl i ret rx kp wx rs al).envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((p.tmpl i ret rx kp wx rs al).envAt k g st.data)))
    (hal : ∀ q ∈ al, q.1.eval ((p.tmpl i ret rx kp wx rs al).envAt k g st.data) = ((p.tmpl i ret rx kp wx rs al).envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {lv : List Leaf} (hrun : run code jumpTargets p.cuts i (p.tmpl i ret rx kp wx rs al).S = some lv) (hret : ∀ lf ∈ lv, ∀ l j, lf.stop = .call l j → j = ret) (hst : ∀ lf ∈ lv, ∀ t j, lf.stop ≠ .callAt t j)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((p.tmpl i ret rx kp wx rs al).envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) (hpl : Placed code k) :
    Eventually (step1 Host.exe) R st := by
  have hseen : Seen S m0 st.data.dmem (ps, psSize) := rw_seen H h hps.state (Nat.succ_pos _)
  have hb1 : ((p.tmpl i ret rx kp wx rs al).envAt k g st.data).base 1 = ps := base_at (i := 0) (r := (ps, psSize)) hrs rfl
  have hv : ((p.tmpl i ret rx kp wx rs al).envAt k g st.data).vars = ghost m0 ps v pt ln := hg
  refine tmpl_walk H h hpl (jt := jumpTargets) (cuts := p.cuts) hrun hrs (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ (hrl r hr).2, hpw⟩) hpc (fun q hq ↦ ?_) (fun w hm ↦ ?_) nofun hal nofun (fun b hb ↦ ?_)
    (allOf_of_forall fun lf hlf ↦ ?_) hr cont
  · exact (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hseen) fun hr ↦ (hrl r hr).1
  · rcases List.mem_cons.mp hq with rfl | hq
    · show rspOf st.data = _
      rw [h.rsp, ← H.gf0]
      exact (frame_ptr H hrs 0).symm
    · exact (List.mem_append.mp hq).elim (hrx q) fun hq ↦ (hkr q hq).trans (ghost_val hv (hsh.keep q (hkp q hq)).1).symm
  · rcases List.mem_cons.mp hm with rfl | hm
    · refine frame_in H hrs ?_
      show ByteWord _ _ 8 (Env.base _ 1 + BitVec.ofInt 64 0)
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hw.state
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w', hm', rfl⟩ := List.mem_map.mp hm
        refine frame_in H hrs ?_
        show ByteWord _ _ 8 (Sym.eval _ _)
        rw [ghost_val hv (hsh.ws w' hm').1]
        exact hw.ws w' hm'
      · exact hwx w hm
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2, h3⟩ := hsh.bounds b hm
    exact frame_bound H (n := frameSize) (by show ((p.tmpl i ret rx kp wx rs al).regions g)[0]? = _; rw [hrs]; rfl) h1 h2 h3
  · cases hs : lf.stop with
    | call l j => show (Host.addrOf (k + ret)).toBitVec = (Host.addrOf (k + j)).toBitVec; rw [hret lf hlf l j hs]
    | callAt t j => exact absurd hs (hst lf hlf t j)
    | _ => trivial

/-- **What a leaf of such a walk leaves**, where the walk writes the ranges `lim`: `L` of the frame, of the `ProverState`, and of a region `2` in a held block. -/
theorem site_leaf {A : Cut2} {g : Nat → BitVec 64} {rl own kp : List (BitVec 64 × Nat)} (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data)
    (hrs : A.regions g = siteRs m0 ps rl) (hrl : ∀ r ∈ rl, Seen S m0 st.data.dmem r ∧ Apart ps psSize r.1 r.2) (hpw : rl.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {lf : Leaf} {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') {L : List (Nat × Nat)} {o f' : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = depth m0 + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ r ∈ lim, r.1 = 0 ∧ (r.2.2 = 8 ∨ 8 ≤ r.2.1 ∧ (r.2.1 - 8, r.2.2 - 8) ∈ L) ∨ r.1 = 1 ∧ r.2.2 ≤ psSize ∨ r.1 = 2 ∧ ∀ b ∈ rl, r.2.2 ≤ b.2 ∧ ∀ q, InRange b.1 b.2 q → InRegions own q ∧ ¬ InRegions kp q)
    (h1 : rl.length ≤ 1) (hL : ∀ r ∈ L, r.2 ≤ 3072) (hkp : ∀ b ∈ kp, b ∈ own) :
    KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st'.data ∧ Since m0 rw ps L kp st.data.dmem st'.data.dmem ∧
      (∀ a n, a + n ≤ psSize → (∀ r ∈ lim, r.1 = 1 → a + n ≤ r.2.1 ∨ r.2.2 ≤ a) → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, InRegions own q → ¬ InRegions rl q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hseen : Seen S m0 st.data.dmem (ps, psSize) := rw_seen H h hps.state (Nat.succ_pos _)
  have hpsw := hseen.noWrap
  have e1 : ∀ b n, (A.regions g)[1]? = some (b, n) → b = ps ∧ n = psSize := fun b n hb ↦ by rw [hrs] at hb; simpa [eq_comm] using hb
  have e2 : ∀ b n, (A.regions g)[2]? = some (b, n) → (b, n) ∈ rl := fun b n hb ↦ by
    rw [hrs] at hb
    exact List.mem_of_getElem? (i := 0) hb
  obtain ⟨g1, g2, g3⟩ := tmpl_leaf H h hrs (fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hseen) fun hr ↦ (hrl r hr).1) (List.pairwise_cons.mpr ⟨fun r hr ↦ (hrl r hr).2, hpw⟩) hl hsp ho hw fun r hr ↦ by
    rcases hlim r hr with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩
    · refine .inl ⟨h0, h2.elim (fun h2 ↦ by rw [h2]; decide) fun h2 ↦ ?_⟩
      have := hL _ h2.2
      simp only at this
      show _ ≤ 3080
      omega
    · exact .inr ⟨by omega, fun b n hb ↦ by rw [h0] at hb; obtain ⟨rfl, rfl⟩ := e1 b n hb; exact ⟨h2, fun q hq ↦ .inl ⟨_, hps.state, hq⟩⟩⟩
    · exact .inr ⟨by omega, fun b n hb ↦ by rw [h0] at hb; exact ⟨(h2 _ (e2 b n hb)).1, fun q hq ↦ .inr ((h2 _ (e2 b n hb)).2 q hq).1⟩⟩
  have hrlw : ∀ b ∈ rl, NoWrap b.1 b.2 := fun b hb ↦ (hrl b hb).1.noWrap
  -- a byte of the other regions that no range of the walk has
  have key : ∀ q, ¬ scratchRet m0 S q → (∀ r ∈ lim, r.1 = 1 → ¬ (ps.toNat + r.2.1 ≤ q.toNat ∧ q.toNat < ps.toNat + r.2.2)) → (∀ b ∈ rl, ¬ InRange b.1 b.2 q ∨ ∀ r ∈ lim, r.1 ≠ 2) → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ha hb ↦ g3 q hq fun r hr hn b n hbn ⟨h5, h6⟩ ↦ by
      rcases hlim r hr with ⟨h0, -⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩
      · exact hn h0
      · rw [h0] at hbn
        obtain ⟨rfl, rfl⟩ := e1 b n hbn
        exact ha r hr h0 ⟨h5, h6⟩
      · rw [h0] at hbn
        have hm := e2 b n hbn
        refine (hb _ hm).elim (fun hx ↦ hx ((inRange_iff (hrlw _ hm)).mpr ?_)) fun hx ↦ hx r hr h0
        have := (h2 _ hm).1
        simp only at this ⊢
        omega
  refine ⟨g1, ⟨frSame_sub g2 fun r hr ↦ ?_, fun b hb q hq ↦ ?_, fun q hq hn ↦ ?_⟩, fun a n h2 h3 q hq ↦ ?_, fun q ⟨b, hb, hq⟩ hn ↦ ?_⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hr', h0⟩ := List.mem_filter.mp hr'
    have h0 : r'.1 = 0 := by simpa using h0
    rcases hlim r' hr' with ⟨-, h2 | h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
    · exact .inl (by show r'.2.2 - 8 = 0; omega)
    · exact .inr h2.2
    · omega
    · omega
  · refine key q (h.own_stk H (hkp b hb) hq) (fun r hr h0 hx ↦ ?_) fun b' hb' ↦ ?_
    · have h2 : r.2.2 ≤ psSize := by
        rcases hlim r hr with ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
        · omega
        · exact h5
        · omega
      exact h.own_rw H (hkp b hb) hq ⟨_, hps.state, (inRange_iff hpsw).mpr (by simp only; omega)⟩
    · by_cases hx : ∃ r ∈ lim, r.1 = 2
      · obtain ⟨r, hr, h0⟩ := hx
        rcases hlim r hr with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨-, h5⟩
        · omega
        · omega
        · exact .inl fun hx ↦ ((h5 b' hb').2 q hx).2 ⟨b, hb, hq⟩
      · exact .inr fun r hr h0 ↦ hx ⟨r, hr, h0⟩
  · refine key q (fun hs ↦ H.stk_blocks hs (inl_reg hq)) (fun r hr h0 hx ↦ hn ?_) fun b' hb' ↦ ?_
    · have h2 : r.2.2 ≤ psSize := by
        rcases hlim r hr with ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
        · omega
        · exact h5
        · omega
      exact (inRange_iff hpsw).mpr (by simp only; omega)
    · by_cases hx : ∃ r ∈ lim, r.1 = 2
      · obtain ⟨r, hr, h0⟩ := hx
        rcases hlim r hr with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨-, h5⟩
        · omega
        · omega
        · exact .inl fun hx ↦ let ⟨b, hb, hin⟩ := ((h5 b' hb').2 q hx).1; h.own_rw H hb hin hq
      · exact .inr fun r hr h0 ↦ hx ⟨r, hr, h0⟩
  · have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
    have hpsw' : ps.toNat + psSize ≤ 2 ^ 64 := hpsw
    have ea : (ps + BitVec.ofNat 64 a).toNat = ps.toNat + a := toNat_add_ofNat _ _ (by omega)
    have hq' := (inRange_iff (show (ps + BitVec.ofNat 64 a).toNat + n ≤ 2 ^ 64 by omega)).mp hq
    rw [ea] at hq'
    have hin : InRange ps psSize q := (inRange_iff (show NoWrap ps psSize from hpsw)).mpr (by omega)
    refine key q (fun hs ↦ H.stk_blocks hs (inl_reg ⟨_, hps.state, hin⟩)) (fun r hr h0 hx ↦ ?_) fun b' hb' ↦ .inl fun hx ↦ not_both_of_apart (hrl b' hb').2 hpsw (hrlw b' hb') hin hx
    have := h3 r hr h0
    omega
  · refine key q (h.own_stk H hb hq) (fun r hr h0 hx ↦ ?_) fun b' hb' ↦ .inl fun hx ↦ hn ⟨b', hb', hx⟩
    have h2 : r.2.2 ≤ psSize := by
      rcases hlim r hr with ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
      · omega
      · exact h5
      · omega
    exact h.own_rw H hb hq ⟨_, hps.state, (inRange_iff hpsw).mpr (by simp only; omega)⟩

end

/-! ## The stages of the copy, from the last -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines' : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {ps : BitVec 64} {t : PsArgs} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr} {k : Nat} {p : Place} {v : Nat → BitVec 64} {x : E} {d0 : DataMem}

/-- The three words of the proof's `Vec`, as an environment with the `ProverState` at region 1 loads them. -/
theorem vec_loads {E : Env} (hT : TranscriptIn σ' E.mem0 ps t sp bytes pv) (hb : E.base 1 = ps) :
    E.load 1 240 8 = pv.cap ∧ E.load 1 248 8 = pv.ptr ∧ E.load 1 256 8 = BitVec.ofNat 64 (t.proof ++ bytes).length := by
  obtain ⟨⟨h0, h8, h16, -⟩, -⟩ := hT.2.2.1
  have key : ∀ {o : Nat} {y : BitVec 64}, ByteWord E.mem0 (ps + BitVec.ofNat 64 o) 8 y → E.load 1 o 8 = y := fun {o y} h ↦
    NativeRustcProverX64.Transcript.Sample.load_slot fun i hi ↦ by rw [hb, ← addr_add]; exact h i hi
  refine ⟨key (.of h0 rfl), key (o := 248) ?_, key (o := 256) ?_⟩
  · rw [show ps + BitVec.ofNat 64 248 = ps + BitVec.ofNat 64 240 + 8#64 from (addr_add ps 240 8).symm]
    exact .of h8 rfl
  · rw [show ps + BitVec.ofNat 64 256 = ps + BitVec.ofNat 64 240 + 16#64 from (addr_add ps 240 16).symm]
    exact .ofNat h16

/-- No challenge waits: the `ProverState`'s first word is zero. -/
theorem tag_word {d : DataMem} (hT : TranscriptIn σ' d ps t sp bytes pv) : WordAt d ps 8 0 := by
  obtain ⟨B, hB, hat⟩ := hT.2.1
  have h8 : BytesAt d ps (B.take 8) := fun i hi ↦ by
    rw [List.length_take] at hi
    rw [hat i (by omega), List.getElem_take]
  rw [NativeProver.Transcript.take_tag hB hT.1] at h8
  exact wordAt_of_digits (by decide) fun i hi ↦ by
    have := h8 i (by simpa using hi)
    rw [this]
    interval_cases i <;> rfl

omit [Host] in
/-- The registers that the place keeps, at a leaf that has them. -/
theorem regs_leaf [Host] {A : Cut2} {g : Nat → BitVec 64} {pt ln : BitVec 64} {lf : Leaf} {st' : MachineState} (hg : g = ghost m0 ps v pt ln) (hl : lf.Holds (A.envAt k g st.data) k st') {l kp : List (Reg64 × Sym)}
    (ha : argOk lf.S l = true) (hs : ∀ r ∈ kp, r ∈ l ∧ plain r.2 = true) : RegsOk v kp st'.data := fun r hr ↦
  (tmpl_reg hl (of_argOk ha (hs r hr).1)).trans (ghost_val hg (hs r hr).2)

/-! ### The transcript after the two stores -/

/-- **The sponge changed**, and nothing else of the `ProverState` and its blocks. -/
theorem transcript_observed {d d' : DataMem} {sp' : Sponge} (hT : TranscriptIn σ' d ps t sp bytes pv) (hg : sp'.ground = none) (hfs : FsAt d' ps sp') (hsame : ∀ q, InRange (ps + BitVec.ofNat 64 240) 48 q → d'.get? q = d.get? q)
    (hblk : ∀ b ∈ ({ t.heap with proof := pv } : PsHeap).blocks, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) (hw : NoWrap ps psSize) : TranscriptIn σ' d' ps t sp' bytes pv := by
  have hP : ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } := hT.2
  have hlive := ProverAsm.Transcript.X64Tier.ProverStateAt.live hP
  have inb : ∀ {b}, b ∈ pv.block 1 → b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := fun hb ↦ by
    unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_left _ hb
  have ino : ∀ {b}, b ∈ openBlocks t.heap → b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := fun hb ↦ by
    unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb
  have h48 : ∀ {a n : Nat}, 240 ≤ a → a + n ≤ 288 → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → d'.get? q = d.get? q := fun {a n} h1 h2 q hq ↦ hsame q (by
    have h288 : ps.toNat + 288 ≤ 2 ^ 64 := hw
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
    have h3 : (ps + BitVec.ofNat 64 a).toNat = ps.toNat + a := toNat_add_ofNat _ _ (by omega)
    have h4 : (ps + BitVec.ofNat 64 240).toNat = ps.toNat + 240 := toNat_add_ofNat _ _ (by omega)
    have h5 := (inRange_iff (show NoWrap (ps + BitVec.ofNat 64 a) n by unfold NoWrap; omega)).mp hq
    exact (inRange_iff (show NoWrap (ps + BitVec.ofNat 64 240) 48 by unfold NoWrap; omega)).mpr (by omega))
  refine ⟨hg, ps_put (h := { t.heap with proof := pv }) hP hfs (ProverAsm.Transcript.X64Tier.BytesVecAt.keep_rt (R := fun q ↦ d'.get? q ≠ d.get? q) hP.2.1 (fun _ hq ↦ Classical.not_not.mp hq) (fun i hi hx ↦ hx (h48 (a := 240) (n := 24) le_rfl (by decide) _ (inRange_lt' hi)))
    fun b hb i hi hx ↦ hx (hblk b (inb hb) _ (inRange_lt' hi))) (fun b hb ↦ hlive b (ino hb)) (fun q hq ↦ ?_) hP.2.2.2.2.2.2⟩
  rcases hq with hq | ⟨b, hb, hq⟩
  · exact h48 (by decide) (by decide) q hq
  · exact hblk b (ino hb) q hq

/-- **`xs` stored after the proof's bytes** and the length raised; nothing else of the `ProverState` and its blocks changed. -/
theorem transcript_pushed {d d' : DataMem} {xs : List UInt8} (hT : TranscriptIn σ' d ps t sp bytes pv) (hroom : (t.proof ++ bytes).length + xs.length ≤ pv.cap.toNat)
    (hlen : WordAt d' (ps + BitVec.ofNat 64 256) 8 ((t.proof ++ bytes).length + xs.length)) (hxs : BytesAt d' (pv.ptr + BitVec.ofNat 64 (t.proof ++ bytes).length) xs)
    (hsame : ∀ a n, a + n ≤ psSize → (a + n ≤ 256 ∨ 264 ≤ a) → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → d'.get? q = d.get? q)
    (hblk : ∀ b ∈ openBlocks t.heap, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) (hold : ∀ i < (t.proof ++ bytes).length, d'.get? (pv.ptr + BitVec.ofNat 64 i) = d.get? (pv.ptr + BitVec.ofNat 64 i))
    (hmap : ∀ b ∈ pv.block 1, Mapped d' b.1 b.2) : TranscriptIn σ' d' ps t sp (bytes ++ xs) pv := by
  have hP : ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } := hT.2
  have hlive := ProverAsm.Transcript.X64Tier.ProverStateAt.live hP
  obtain ⟨⟨h1, h2, -, -⟩, h4, h5⟩ := hP.2.1
  have ino : ∀ {b}, b ∈ openBlocks t.heap → b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := fun hb ↦ by
    unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb
  refine ⟨hT.1, ?_⟩
  rw [← List.append_assoc]
  refine ps_put (h := { t.heap with proof := pv }) hP (ProverAsm.Transcript.X64Tier.FsAt.keep (R := fun q ↦ d'.get? q ≠ d.get? q) hP.1 (fun _ hq ↦ Classical.not_not.mp hq) fun i hi hx ↦ hx ?_)
    ⟨⟨h1.of_agree fun i hi ↦ ?_, h2.of_agree fun i hi ↦ ?_, ?_, ?_⟩, fun b hb ↦ ⟨(h4 b hb).1, hmap b hb, (h4 b hb).2.2⟩, ?_⟩ (fun b hb ↦ hlive b (ino hb)) (fun q hq ↦ ?_) hP.2.2.2.2.2.2
  · refine hsame 0 240 (by decide) (.inl (by decide)) _ ?_
    rw [BitVec.add_zero]
    exact inRange_lt' hi
  · exact hsame 240 8 (by decide) (.inl (by decide)) _ (inRange_lt' hi)
  · show d'.get? (ps + BitVec.ofNat 64 240 + 8#64 + BitVec.ofNat 64 i) = d.get? (ps + BitVec.ofNat 64 240 + 8#64 + BitVec.ofNat 64 i)
    rw [show ps + BitVec.ofNat 64 240 + 8#64 = ps + BitVec.ofNat 64 248 from addr_add ps 240 8]
    exact hsame 248 8 (by decide) (.inl (by decide)) _ (inRange_lt' hi)
  · show WordAt d' (ps + BitVec.ofNat 64 240 + 16#64) 8 _
    rw [show ps + BitVec.ofNat 64 240 + 16#64 = ps + BitVec.ofNat 64 256 from addr_add ps 240 16, List.length_append]
    exact hlen
  · rw [List.length_append]; exact hroom
  · exact ProverAsm.Commit.X64.LeafHash.bytesAt_append (fun i hi ↦ (hold i hi).trans (h5 i hi)) hxs
  · rcases hq with hq | ⟨b, hb, hq⟩
    · exact hsame 264 24 (by decide) (.inr (by decide)) q hq
    · exact hblk b hb q hq

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hsh : Shape p) (hpl : Placed code k)
include H hps hsh hpl

/-- **From the 24 bytes' store**, with room for them: the proof has the bytes of `x`. -/
theorem head_step (hok : p.headOk = true) (hx : LimbsOf p v x) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data) (hpc : st.pc = Host.addrOf (k + p.head))
    (hr : Reaches s0 st) (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (hroom : (t.proof ++ bytes).length + 24 ≤ pv.cap.toNat) (hw : Words p v m0 ps st.data.dmem) (hk : RegsOk v p.keep st.data)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 (t.proof ++ bytes).length) (hvec : ByteWord st.data.dmem (gf m0 592) 8 (ps + 240#64)) (hs : Since m0 rw ps p.dirty (l1 ++ l2) d0 st.data.dmem)
    (cont : ∀ st', Sent rt S σ T pool wp tb cell sc blocks rw W m0 lines' l1 l2 s0 ps t k p v d0 sp (bytes ++ x.toBytes) st' σ' pv → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  unfold Place.headOk at hok
  split at hok
  case h_2 => exact absurd hok (by decide)
  rename_i lf hrun
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨hst, hwr⟩, hargs⟩, hlen⟩, hlimb⟩ := hok
  generalize hln : (t.proof ++ bytes).length = ln at hroom hsi
  have hc63 : pv.cap.toNat < 2 ^ 64 := pv.cap.isLt
  -- the block and the 24 bytes after the proof's
  have hblk : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] := ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (n := ln) (by omega)
  have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ l1 ++ pv.block 1 ++ l2 := List.mem_append_left _ (List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _))
  have hbs := own_seen H h hmem
  have hbw : pv.ptr.toNat + 1 * pv.cap.toNat ≤ 2 ^ 64 := hbs.noWrap
  have hseen : Seen S m0 st.data.dmem (pv.ptr + BitVec.ofNat 64 ln, 24) := hbs.part (by simp only; omega) (by decide)
  have hin : ∀ {a n : Nat} {q : BitVec 64}, a + n ≤ pv.cap.toNat → (InRange (pv.ptr + BitVec.ofNat 64 a) n q ↔ pv.ptr.toNat + a ≤ q.toNat ∧ q.toNat < pv.ptr.toNat + a + n) := fun {a n q} h1 ↦ by
    by_cases h0 : n = 0
    · subst h0; exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ by omega⟩
    have e : (pv.ptr + BitVec.ofNat 64 a).toNat = pv.ptr.toNat + a := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (show (pv.ptr + BitVec.ofNat 64 a).toNat + n ≤ 2 ^ 64 by omega), e]
  have hsub : ∀ q, InRange (pv.ptr + BitVec.ofNat 64 ln) 24 q → InRange pv.ptr (1 * pv.cap.toNat) q := fun q hq ↦ by
    have h1 := (hin (by omega)).mp hq
    exact (inRange_iff (show NoWrap pv.ptr (1 * pv.cap.toNat) from hbs.noWrap)).mpr (by omega)
  have hpb : Apart ps psSize pv.ptr (1 * pv.cap.toNat) := rw_own H h hps.state (Nat.succ_pos _) hmem
  have hpa : Apart ps psSize (pv.ptr + BitVec.ofNat 64 ln) 24 := Fragment.apart_of_disjoint (by decide) (by decide) (rw_wrap H hps.state) hseen.noWrap fun q h1 h2 ↦
    not_both_of_apart hpb (rw_wrap H hps.state) hbs.noWrap h1 (hsub q h2)
  have hrl : ∀ r ∈ [(pv.ptr + BitVec.ofNat 64 ln, 24)], Seen S m0 st.data.dmem r ∧ Apart ps psSize r.1 r.2 := fun r hm ↦ by rw [List.mem_singleton.mp hm]; exact ⟨hseen, hpa⟩
  -- the other held blocks are not the proof's
  have hnd := own_nodup h
  have hdis : ∀ b ∈ l1 ++ l2, b ∉ pv.block 1 := fun b hb hx ↦ by
    have h1 := List.nodup_append.mp hnd
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hb).elim (fun hb ↦ h2.2.2 b hb b hx rfl) fun hb ↦ h1.2.2 b (List.mem_append_right _ hx) b hb rfl
  have hown : ∀ b ∈ l1 ++ l2, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hoff : ∀ q, InRange pv.ptr (1 * pv.cap.toNat) q → ¬ InRegions (l1 ++ l2) q := fun q hq ⟨b, hb, hx⟩ ↦
    hdis b hb (own_eq h (hown b hb) hmem hx hq ▸ by rw [hblk]; exact List.mem_singleton_self _)
  -- the template
  have hrs : p.atHead.regions (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) = siteRs m0 ps [(pv.ptr + BitVec.ofNat 64 ln, 24)] := rfl
  have hb1 : (p.atHead.envAt k (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) st.data).base 1 = ps := base_at (i := 0) (r := (ps, psSize)) hrs rfl
  have hb2 : (p.atHead.envAt k (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) st.data).base 2 = pv.ptr + BitVec.ofNat 64 ln := base_at (i := 1) (r := (pv.ptr + BitVec.ofNat 64 ln, 24)) hrs rfl
  have hv := hT.2.2.1
  refine site_walk H hps hsh (pt := pv.ptr) (ln := BitVec.ofNat 64 ln) rfl h hpc hr hrs hrl (List.pairwise_singleton _ _) hw (fun _ h ↦ h) hk (fun r hm ↦ ?_) (fun w hm ↦ ?_) (fun q hm ↦ ?_) hrun
    (fun l hl l' j e ↦ ?_) (fun l hl t' j e ↦ ?_) ⟨fun st' hl hre ↦ ?_, trivial⟩ hpl
  · rw [List.mem_singleton.mp hm]; exact hsi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · show ByteWord _ (Env.base _ 1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 0)
      rw [hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact .ofNat (tag_word hT)
    · show ByteWord _ (Env.base _ 1 + BitVec.ofNat 64 248) 8 pv.ptr
      rw [hb1, show ps + BitVec.ofNat 64 248 = ps + BitVec.ofNat 64 240 + 8#64 from (addr_add ps 240 8).symm]
      exact .of hv.1.2.1 rfl
  · rw [List.mem_singleton.mp hm]
    show BinOp.apply .add .W64 pv.ptr (BitVec.ofNat 64 ln) = Env.base _ 2 + BitVec.ofInt 64 0
    rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [List.mem_singleton.mp hl, hst] at e; exact absurd e (by simp)
  · rw [List.mem_singleton.mp hl, hst] at e; exact absurd e (by simp)
  have hwL : ∀ r ∈ p.wrH, r ∈ p.dirty := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hr)
  obtain ⟨hk', hs', hlow, hrest⟩ := site_leaf H hps hsh (kp := l1 ++ l2) (L := p.wrH) h hrs hrl (List.pairwise_singleton _ _) hl (of_argOk hargs (r := (.rsp, .ptr 0 8)) (by simp)) (Nat.add_comm 8 _) hwr (fun r hm ↦ ?_)
    (by simp) (fun r hr ↦ hsh.small r (hwL r hr)) hown
  · simp only [List.mem_cons, Place.lims, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨r', hr', rfl⟩
    · exact .inr (.inl ⟨rfl, by decide⟩)
    · refine .inr (.inr ⟨rfl, fun b hb ↦ ?_⟩)
      rw [List.mem_singleton.mp hb]
      exact ⟨le_rfl, fun q hq ↦ ⟨⟨_, hmem, hsub q hq⟩, hoff q (hsub q hq)⟩⟩
    · exact .inl ⟨rfl, .inr ⟨by simp only; omega, by simpa using hr'⟩⟩
  have hlw : ∀ a n, a + n ≤ psSize → (a + n ≤ 256 ∨ 264 ≤ a) → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → st'.data.dmem.get? q = st.data.dmem.get? q := fun a n h1 h2 ↦ hlow a n h1 fun r hm h0 ↦ by
    simp only [List.mem_cons, Place.lims, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨r', -, rfl⟩
    · exact h2
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  have hpc' : st'.pc = Host.addrOf (k + p.next) := by have := hl.2.2; rw [hst] at this; exact this
  have hxl : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
  refine cont st' ⟨hpc', hre, hk', transcript_pushed hT (by rw [hln, hxl]; exact hroom) ?_ ?_ hlw (fun b hb q hq ↦ hs'.written q ⟨b, hps.opens b hb, hq⟩ ?_) (fun i hi ↦ ?_) (fun b hb ↦ ?_),
    regs_leaf rfl hl hargs fun r hr ↦ ⟨by simp [hr], (hsh.keep r hr).1⟩, ?_, hw.keep hsh hs'.frame fun r hr ↦ .inr (hwL r hr), hvec.keep hs'.frame hsh.c592 (by decide), hs.trans (hs'.sub (fun r hr ↦ .inr (hwL r hr)) fun _ h ↦ h)⟩
  · -- the length
    have e : (Sym.bin .add .W64 (.lit 24) (.var 31)).eval (p.atHead.envAt k (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) st.data) = BitVec.ofNat 64 (ln + 24) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 ln) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.ofNat_add]
    have e' : (Sym.bin .add .W64 (.var 31) (.lit 24)).eval (p.atHead.envAt k (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) st.data) = BitVec.ofNat 64 (ln + 24) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 ln) (BitVec.ofNat 64 24) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
    have hn : (BitVec.ofNat 64 (ln + 24)).toNat = ln + 24 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hln, hxl, ← hn]
    have hr1 : (p.atHead.regions (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)))[1]? = some (ps, psSize) := by rw [hrs]; rfl
    rcases hlen with hlen | hlen
    · have := leaf_word hl.1 hlen hr1; rwa [e] at this
    · have := leaf_word hl.1 hlen hr1; rwa [e'] at this
  · -- the 24 bytes
    rw [hln]
    intro i hi
    have hi3 : i / 8 < 3 := by omega
    have h1 := leaf_word hl.1 (hlimb (i / 8) hi3) (show (p.atHead.regions (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)))[2]? = some (pv.ptr + BitVec.ofNat 64 ln, 24) by rw [hrs]; rfl)
    have h2 := ByteWord.of h1 rfl (i % 8) (Nat.mod_lt _ (by decide))
    rw [ghost_val (E := p.atHead.envAt k (ghost m0 ps v pv.ptr (BitVec.ofNat 64 ln)) st.data) rfl (hsh.limb _ hi3), hx _ hi3 _ (Nat.mod_lt _ (by decide)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi] at h2
    exact h2
  · intro hx
    have hd := (List.pairwise_cons.mp hT.2.2.2.2.2.2.2.2).1 b (by unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
    exact not_both_of_apart hd (rw_wrap H hps.state) (rw_wrap H (hps.opens b hb)) hx hq
  · -- the proof's old bytes
    have hi : i < ln := by rw [← hln]; exact hi
    have e : (pv.ptr + BitVec.ofNat 64 i).toNat = pv.ptr.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine hrest _ ⟨_, hmem, (inRange_iff (show NoWrap pv.ptr (1 * pv.cap.toNat) from hbs.noWrap)).mpr (by omega)⟩ fun ⟨b, hb, hx⟩ ↦ ?_
    rw [List.mem_singleton.mp hb] at hx
    have := (hin (by omega)).mp hx
    omega
  · exact fun i hi ↦ live_byte hk'.la (hk'.own.live b (List.mem_append_left _ (List.mem_append_right _ hb))) (inRange_lt' hi) |>.1
  · have := tmpl_reg hl (of_argOk hargs (r := (p.out, .ptr 1 0)) (by simp))
    rw [this]
    show Env.base _ 1 + BitVec.ofInt 64 0 = ps
    rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.Products.Push
