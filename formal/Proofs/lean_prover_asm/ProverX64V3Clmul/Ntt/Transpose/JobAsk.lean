module

public import ProverX64V3Clmul.Ntt.Transpose.JobGrow
public import ProverAsm.Runtime.OnceOwner
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: from a tile's start to its end, or to `posix_memalign`

`start_seg` is the segment from the tile's start (`c98`) or the return of `register` (`c365`). With lines enough the
tile runs to its end. Else the closure calls `do_reserve_and_handle`, and the segment ends at `posix_memalign`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverX64V3Clmul.Ntt.GatheredRun (scratchF_congr lines_mapped)

set_option Elab.async false

@[expose] public section

/-- **At the entry of `posix_memalign`** in the growth for tile `u`, reached from the memory `d` at the segment's start.
The call returns to directive `i` of `finish_grow`. -/
structure Asking [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (d : DataMem) (s : MachineState) :
    Prop where
  nums : Nums t line len nc
  four : 4 ≤ nc.toNat
  top : nc.toNat ≤ 2 * t.need + 4
  still : Still D t c m0 u s.data.dmem
  caller : Caller k D t c m0 u len sv s.data.dmem
  scr : ScratchF s.data.dmem (cellAt D c) line (2 ^ 64 - 1) len
  kept : Kept d s.data.dmem
  place : ∃ (i : Nat) (v : BitVec 64) (e : DataMem),
    ReservePcsSeg.AtMemalign (resOf k m0 (cellAt D c) line sv) ka kf i nc v e s ∧
      ((line.2 = 0 ∧ i = 98 ∧ v = sv .r12) ∨ (line.2 ≠ 0 ∧ i = 66 ∧ v = 64#64 ∧
        ReservePcsSeg.W8 s.data.dmem (gb m0 + 24#64) (BitVec.ofNat 64 line.2)))

end

public section

/-- `do_reserve_and_handle` starts with its label. -/
theorem reserve_at : ProverX64V3Clmul.Std.AllocGlobal2.code[0]? = some (.label pcsReserveSym) := by decide +kernel

/-- A value below `2 ^ 64`, as a register. -/
theorem reg_small {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

/-- A register is its number. -/
theorem reg_eq {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A loaded word of the cell where the two cells agree** gives one line. -/
theorem line_agree {d d' : DataMem} {cell : BitVec 64} {l l' : BitVec 64 × Nat} {f len : Nat} (h : ScratchAt d cell l)
    (h' : ScratchF d' cell l' f len)
    (hs : ∀ q, InRange cell scratchCellBytes q → q ≠ cell + 32#64 → d'.get? q = d.get? q) : l' = l := by
  refine line_eq h h' fun i hi => hs _ (inRange_self (by unfold scratchCellBytes; omega)) fun e => ?_
  have := ReservePcsSeg.off_inj (o := i) (o' := 32) (by omega) (by decide) e
  omega

section
variable [Host] {k ka kf : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64} {nc : BitVec 64} {st : MachineState}

/-- **The cut after `do_reserve_and_handle`** in a state with its frame and the shared bytes: the cell need only be data
memory. -/
theorem c379_move (h : Site D t)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hstk : rspOf m0 = D.stk c.worker) (hco : ClaimOf D.T D.job.tasks c) {G : Nat → BitVec 64} {r0 : BitVec 64}
    (hG : HG (gx D t c m0 u) G) (hV : VG (gx D t c m0 u) G) {s : MachineData} {e : DataMem} {pc : Int64}
    (ha : Anch k m0 r0 c379 G ⟨{ s with dmem := e }, pc⟩)
    (hag : ∀ q, Own D t c m0 q → ¬ InRange (cellAt D c) scratchCellBytes q → s.dmem.get? q = e.get? q)
    (hcm : Mapped s.dmem (cellAt D c) scratchCellBytes) : Anch k m0 r0 c379 G ⟨s, pc⟩ := by
  have hroom := h.room
  have hro : ∀ q, Shared t D.job.data q → s.dmem.get? q = e.get? q := fun q hq =>
    hag q (.inr (.inr hq)) ((h.bytes q (.inl hq)).2.2.2.2 _ hco.2.2)
  have off : ∀ (j : Nat) (b : BitVec 64) (n : Nat), (c379.regions G)[j]? = some (b, n) → j ≠ 8 → ∀ i < n,
      s.dmem.get? (b + BitVec.ofNat 64 i) = e.get? (b + BitVec.ofNat 64 i) := fun j b n hb hj =>
    ha.all (D := D) (t := t) (c := c) (u := u) rfl (j := 14) rfl (by decide) (fun _ => hG) (fun _ => hV)
      (R := fun q => s.dmem.get? q = e.get? q)
      (fun i hi => hag _ (.inl ⟨i, hi, rfl⟩) fun hc => h.ok.cell_loc hco.2.2 hc
        (LocalJob.scratch_local hstk hco (frame_stk hp.2.2.2.1 (by omega) hi)))
      (fun q hq i hi => hro _ (ro_shared (σ := D.σ) (line := (0#64, 0)) (u := u) (d := m0.dmem) hp.1
        ⟨q, hq, inRange_self hi⟩))
      (fun i hi => hro _ (.inr ⟨"memcpy", by simp [slotSyms], inRange_self hi⟩))
      (fun i hi => hro _ (.inr ⟨"memset", by simp [slotSyms], inRange_self hi⟩)) j b n hb fun h8 => absurd h8 hj
  refine ha.move movable_c379 (d := s) (fun _ _ => rfl) (fun j b n hb i hi => ?_) off
  by_cases hj : j = 8
  · subst hj
    have h8 : (c379.regions G)[8]? = some (cellAt D c, 40) := by
      show some (G 29, 40) = _
      rw [show G 29 = cellAt D c from hG.2.2.2.2.1]
    rw [h8] at hb
    cases hb
    exact hcm i hi
  · show (s.dmem.get? _).isSome
    rw [off j b n hb hj i hi]
    exact ha.wf.mapped j b n hb i hi

/-- **The caller's cut** at the call of `do_reserve_and_handle`. -/
theorem caller_of (h : Site D t) (r : Rest D t c m0 γ line st.data.dmem)
    (hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem) {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g s (rtRel x.Rel))
    (hm : Match (c98.envAt k g s.data) w98.S8 s1.data) (hsp : rspOf s1.data = rspOf m0 - 176#64)
    (hmo : MemOk x s1.data.dmem) (hlen : (Sym.load 8 24 8).eval (c98.envAt k g s.data) = BitVec.ofNat 64 len)
    (h70 : v70S.eval (c98.envAt k g s.data) = BitVec.ofNat 64 (t.need - len)) :
    Caller k D t c m0 u len (reg s1.data) s1.data.dmem := by
  subst hxe
  have hx := jctx_ok h r u
  obtain ⟨⟨hHG, -⟩, hVG⟩ := hA.p
  have hG : HG (gx D t c m0 u) (gC [(69, .load 8 24 8), (70, v70S)] [] [] (c98.envAt k g s.data) s1.data) := hHG
  have hV : VG (gx D t c m0 u) (gC [(69, .load 8 24 8), (70, v70S)] [] [] (c98.envAt k g s.data) s1.data) := hVG
  refine ⟨gC [(69, .load 8 24 8), (70, v70S)] [] [] (c98.envAt k g s.data) s1.data, hG, hV, hlen, h70,
    fun s2 hreg hsp2 hag hcm => c379_move h r.pre r.stk r.claim hG hV (e := s1.data.dmem) ?_ hag hcm⟩
  have hG2 : HG (jctx D t c m0 γ.rt line u st.data.dmem) (gC [(69, .load 8 24 8), (70, v70S)] [] []
      (c98.envAt k g s.data) { s2 with dmem := s1.data.dmem }) := hHG
  have hV2 : VG (jctx D t c m0 γ.rt line u st.data.dmem) (gC [(69, .load 8 24 8), (70, v70S)] [] []
      (c98.envAt k g s.data) { s2 with dmem := s1.data.dmem }) := hVG
  exact Anch.back (m0 := m0) (B := c379) (d2 := { s2 with dmem := s1.data.dmem }) hA hw hm w98_8 (Nat.le_refl 14) rfl
    hreg (hsp2.trans (by rw [hsp])) rfl fun q hq =>
      aliasesV_eval (c := c379) (d := { s2 with dmem := s1.data.dmem }) hx rfl hG2 hV2 hmo q hq

/-- **From the call of `do_reserve_and_handle` to `posix_memalign`**, or to `handle_error` if the tile
needs `2 ^ 55` lines or more. The state `s` is at the tile's start, and it differs from the segment's start in the
cell's state byte only. -/
theorem ask_run (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) (b : Base D t c m0 u (γ.tok c.worker) st)
    (r : Rest D t c m0 γ line st.data.dmem) (hu : u < c.stop)
    (hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem) {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g s (rtRel x.Rel))
    (hs : SameOutside st.data.dmem s.data.dmem (· = cellAt D c + 32#64)) {l : BitVec 64 × Nat}
    (hIn : RtIn x s.data l len 0) (hshort : len * 8 < t.chunk) (hfew : l.2 < t.need)
    (hm : Match (c98.envAt k g s.data) w98.S8 s1.data)
    (hpc : Stop.Ok (c98.envAt k g s.data) k s1 (.call reserveLbl 379)) :
    Eventually (jConf D t c m0 γ).tr
      (fun s2 => (D.stop s2 ∧ 2 ^ 55 ≤ t.need) ∨ ∃ sv nc,
        Asking k ka kf D t c m0 u line len sv nc st.data.dmem s2) s1 := by
  subst hxe
  have hsm := h.chunk_le w.claim
  have hx := jctx_ok h r u
  have hroom := h.room
  have h0 : StackOk m0 D.S := b.pre.2.2.2.1
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local b.stk w.claim hq
  obtain ⟨⟨hHG, -, -, -, hmo, -, hdf⟩, hVG⟩ := hA.p
  obtain ⟨_, _, hF0, _⟩ := id hIn
  obtain rfl : l = line := line_agree r.cellAt hF0 fun q _ hne => hs q hne
  have hb8 : (c98.envAt k g s.data).regions[8]? = some (cellAt D c, 40) := by
    show some (g 29, 40) = _
    rw [show g 29 = cellAt D c from hHG.2.2.2.2.1]
  obtain ⟨hlen, -, -⟩ := cell_loads (x := jctx D t c m0 γ.rt l u st.data.dmem) hb8 hF0
  have h43 : (c98.envAt k g s.data).vars 43 = BitVec.ofNat 64 t.chunk := hVG.2.2.2.2.2.2.2.1
  have hle : len ≤ l.2 := hF0.2.2.2.1.2
  have hneed : t.need = (t.chunk + 7) / 8 := rfl
  have h70 : v70S.eval (c98.envAt k g s.data) = BitVec.ofNat 64 (t.need - len) :=
    reg_eq (v70_toNat hlen h43 (by omega) (by omega) (by omega))
  -- the walk's writes: the frame and the borrow flag
  have hwi : writesWithin w98.S8 [(0, 0, 104), (8, 0, 8)] = true := by
    have hok := w98_8
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  obtain ⟨hIn1, hWf⟩ := c98_borrow hx hA (by decide) hm hwi w98_8_flag hIn
  obtain ⟨_, _, hF1, _⟩ := id hIn1
  have hW := hm.sameOutside_within hA.wf hwi
  have hWs : ∀ a, InLim (c98.envAt k g s.data) [(0, 0, 104), (8, 0, 8)] a →
      scratchRet m0 D.S a ∨ InRange (cellAt D c) scratchCellBytes a := fun a ha =>
    (inLim_pair ha).imp (fun ha => jctx_stk h (hx.frameLim (c := c98) rfl (g17_eq hA) (by decide) ha).1)
      fun ha => cell_lim (x := jctx D t c m0 γ.rt l u st.data.dmem) hb8 (by decide) ha
  have h32 : InRange (cellAt D c) scratchCellBytes (cellAt D c + 32#64) := inRange_self (i := 32) (by decide)
  have hs1 : SameOutside st.data.dmem s1.data.dmem
      (fun q => scratchRet m0 D.S q ∨ InRange (cellAt D c) scratchCellBytes q) := fun q hq =>
    (hW q fun ha => hq (hWs q ha)).trans (hs q fun e => hq (.inr (by rw [e]; exact h32)))
  have hjw : ∀ q, scratchRet m0 D.S q ∨ InRange (cellAt D c) scratchCellBytes q → jWr D True t.ClaimW c m0 γ q :=
    fun q hq => hq.elim (fun hq => .inr (.inl hq)) fun hq => .inr (.inr (.inl ⟨trivial, hq⟩))
  have hk0 : Kept st.data.dmem s.data.dmem := r.kept h rfl hA.kept
    (hs.mono fun q e => hjw q (.inr (by rw [e]; exact h32))) (tok_mapped hF0 r.tok)
  have hk1 : Kept st.data.dmem s1.data.dmem := fun q hq => hm.kept_ro hA.wf q (hk0 q hq)
  -- the call's registers
  have hsp : rspOf s1.data = rspOf m0 - 176#64 := (hm.regs .rsp _ w98_8_regs.1).trans (by
    show (c98.envAt k g s.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := g 17) (n := 184) rfl, g17_eq hA, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl)
  have hbase : gb m0 + 128#64 = rspOf m0 - 176#64 := (gb_fr m0 0).trans (BitVec.add_zero _)
  have hcaller := caller_of (len := len) h r hw rfl hA hm hsp (hmo.trans hx hW hWf) hlen h70
  have e1 : (BitVec.ofNat 64 len).toNat = len := reg_small (by omega)
  have e2 : (BitVec.ofNat 64 (t.need - len)).toNat = t.need - len := reg_small (by omega)
  have e3 : (BitVec.ofNat 64 l.2).toNat = l.2 := reg_small (by omega)
  have hcn : NoWrap (cellAt D c) scratchCellBytes := hF1.2.2.2.2.2.2.2.2.2
  have hR : ReservePcsSeg.Room (resOf k m0 (cellAt D c) l (reg s1.data)) s1.data.dmem :=
    w.room h h0 b.stk hk1 (hs1.mono hjw) hcn
  have hptr := ReservePcsSeg.W8.of_wordAt hF1.2.2.1
  rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hptr
  have hret : ReservePcsSeg.W8 s1.data.dmem (gb m0 + 128#64) (Host.addrOf (k + 379)).toBitVec := by
    have e := ReservePcsSeg.W8.of_ret (m := s1.data) fun i hi => by
      rw [hsp, ← hbase, ProverAsm.Runtime.add_ofNat_add]
      exact hR.map _ (by omega)
    rwa [hsp, hpc.2, ← hbase] at e
  have hS : ReservePcsSeg.Start (resOf k m0 (cellAt D c) l (reg s1.data)) (BitVec.ofNat 64 len)
      (BitVec.ofNat 64 (t.need - len)) s1.data :=
    ⟨hsp.trans hbase.symm, (hm.regs .rdi _ w98_8_regs.2.1).trans hHG.2.2.2.2.2.1,
      (hm.regs .rsi _ w98_8_regs.2.2.1).trans hlen, (hm.regs .rdx _ w98_8_regs.2.2.2.1).trans h70,
      hm.regs .rcx _ w98_8_regs.2.2.2.2.1, hm.regs .r8 _ w98_8_regs.2.2.2.2.2, fun _ _ => rfl, hm.df.trans hdf,
      ReservePcsSeg.W8.of_wordAt hF1.2.1, by
        show ReservePcsSeg.W8 s1.data.dmem (cellAt D c + 8#64 + 8#64) l.1
        rw [BitVec.add_assoc]
        exact hptr, hret⟩
  have hcap : (resOf k m0 (cellAt D c) l (reg s1.data)).cap.toNat < 2 ^ 63 := by
    show (BitVec.ofNat 64 l.2).toNat < 2 ^ 63
    rw [e3]
    omega
  have hpc0 : s1.pc = Host.addrOf ka := by
    have e := hpc.1
    rw [reserveLbl_eq] at e
    exact e.trans (hka.label reserve_at)
  have htop : X64.Reserve.newCap (BitVec.ofNat 64 len).toNat (BitVec.ofNat 64 (t.need - len)).toNat
      (BitVec.ofNat 64 l.2).toNat 64 ≤ 2 * t.need + 4 := by
    rw [e1, e2, e3]
    unfold X64.Reserve.newCap
    simp only [show ¬ (64 : Nat) = 1 by decide, ite_false]
    omega
  refine (ReservePcsSeg.to_memalign (C := jConf D t c m0 γ) hka hkf hpc0 hS (by rw [e1, e2]; omega) hcap hR
    (acc_of h h0 b.pre.2.2.2.2.1)).monoR fun s2 hs2 => hs2.imp (fun ⟨hs, hb⟩ =>
      have hf : 2 ^ 55 ≤ t.need := by
        have : 2 ^ 57 ≤ 2 * t.need + 4 := Nat.le_trans hb htop
        omega
      ⟨h.stop hf s2 hs, hf⟩)
      fun ⟨nc, n1, _, n3, n4, nt, n5⟩ => ⟨reg s1.data, nc, ?_⟩
  have nt : nc.toNat ≤ 2 * t.need + 4 := Nat.le_trans nt htop
  rw [e1, e2] at n1
  -- the growth's code wrote below the frame
  have go : ∀ (i : Nat) (v : BitVec 64),
      ReservePcsSeg.AtMemalign (resOf k m0 (cellAt D c) l (reg s1.data)) ka kf i nc v s1.data.dmem s2 →
      ((l.2 = 0 ∧ i = 98 ∧ v = reg s1.data .r12) ∨ (l.2 ≠ 0 ∧ i = 66 ∧ v = 64#64 ∧
        ReservePcsSeg.W8 s2.data.dmem (gb m0 + 24#64) (BitVec.ofNat 64 l.2))) →
      Asking k ka kf D t c m0 u l len (reg s1.data) nc st.data.dmem s2 := fun i v hM hv => by
    have hspan : ∀ q, ReservePcsSeg.Span (gb m0) 0 128 q → scratchRet m0 D.S q := by
      rintro q ⟨o, -, h2, rfl⟩
      exact gb_stk h0 (by omega) (by omega)
    have hs2 : SameOutside s1.data.dmem s2.data.dmem (ReservePcsSeg.Span (gb m0) 0 128) := hM.same
    have hsh : ∀ q, Shared t D.job.data q → s2.data.dmem.get? q = s1.data.dmem.get? q := fun q hq =>
      hs2 q fun h' => (h.bytes q (.inl hq)).1 (loc (hspan q h'))
    have hoff : ∀ q, Shared t D.job.data q ∨ InRange t.out (8 * t.outLen) q →
        s2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      obtain ⟨b1, -, -, -, b5⟩ := h.bytes q hq
      exact (hs2 q fun h' => b1 (loc (hspan q h'))).trans
        (hs1 q fun h' => h'.elim (fun h' => b1 (loc h')) (b5 _ w.claim.2.2))
    refine ⟨⟨hshort, hfew, hle, by omega, n4⟩, n3, nt, (b.still hu).move (fun q hq => hoff q (.inl hq))
      (fun q hq => hoff q (.inr (h.out w.claim hq))), hcaller.move (own_from (fun o h1 h2 => hs2 _ ?_) hsh),
      scratchF_congr hF1 (fun q hq => hs2 q fun h' => h.ok.cell_loc w.claim.2.2 hq (loc (hspan q h')))
        fun i hi => hM.kept _ (hF1.2.2.2.2.2.2.2.1 i hi), fun q hq => hM.kept q (hk1 q hq), i, v, _, hM, hv⟩
    exact ReservePcsSeg.not_span (.inr h1) (by omega) (by decide)
  rcases n5 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine go 98 _ h2 (.inl ⟨?_, rfl, rfl⟩)
    have e := congrArg BitVec.toNat (show BitVec.ofNat 64 l.2 = 0#64 from h1)
    rw [e3] at e
    exact e
  · refine go 66 _ h2 (.inr ⟨fun hz => h1 ?_, rfl, rfl, h3⟩)
    show BitVec.ofNat 64 l.2 = 0#64
    rw [hz]

/-- **The segment's end at `posix_memalign`**: `AlignedIn`, with the boundary `Bd2` at each return. -/
theorem asked_call (h : Site D t) (w : Here D c γ st.data.dmem) (htok : γ.tok c.worker = lineTok line) {A : Prop}
    (hA0 : ¬ A) {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hB : ∀ tk s, Bd2 k ka kf D t c m0 u tk s → B c m0 (i + 1) tk s) {s : MachineState}
    (a : Asking k ka kf D t c m0 u line len sv nc st.data.dmem s)
    (hs : SameOutside st.data.dmem s.data.dmem (jWr D True t.ClaimW c m0 γ)) :
    AlignedIn (D.rt.at γ.rt) 6 (64 * nc.toNat) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
      (jWr D True t.ClaimW c m0 γ) s (SegPost D True A t.ClaimW Q n B c m0 i γ st fun _ => False) := by
  obtain ⟨j, v, e, hM, hv⟩ := a.place
  have hroom := h.room
  have h0 : StackOk m0 D.S := a.still.pre.2.2.2.1
  have hb := gb_toNat h0 (by omega)
  have h01 := h0.1
  have h02 := h0.2.1
  have hr : rspOf s.data = gb m0 := hM.rsp
  have hdi : reg s.data .rdi = gb m0 + 16#64 := hM.rdi
  have hsmall := a.nums.small
  have h4 := a.four
  have hc : SegCall D True t.ClaimW c m0 γ st.data.dmem D.rt.budget s.data :=
    SegCall.of h.ok (h.foot w.claim w.hands) w.claim a.still.stk h0 w.ghost w.solid a.kept hs hM.mid.df (j := 304) hr
      (by omega)
  -- the out word is in the frames of the growth
  have hout : ∀ q, InRange (gb m0 + 16#64) 8 q → ∃ o, 16 ≤ o ∧ o < 24 ∧ q = gb m0 + BitVec.ofNat 64 o := fun q hq =>
    ⟨16 + (q - (gb m0 + 16#64)).toNat, by omega, by
      have : (q - (gb m0 + 16#64)).toNat < 8 := hq
      omega, by
      rw [← ProverAsm.Runtime.add_ofNat_add]
      exact (BarFix.at_off _ q).symm⟩
  -- the lines stay in place across the call
  have hlines : ∀ (σ' : RtState) (G : BitVec 64 → Prop) (s' : MachineState),
      RtPost D.rt D.rt.budget γ.rt σ' G s.data s'.data → Mapped s'.data.dmem line.1 (lineBytes * line.2) := by
    intro σ' G s' hp i hi
    have hpos : 0 < line.2 := Nat.pos_of_ne_zero fun h' => by
      rw [h'] at hi
      exact Nat.not_lt_zero _ hi
    have hj : jWr D True t.ClaimW c m0 γ (line.1 + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr ⟨lineBlock line, by rw [htok]; exact mem_lineTok.2 ⟨rfl, hpos⟩, .inl trivial, inRange_self hi⟩))
    have hf := hc.foot _ hj
    exact hp.1.2 _ (fun h' => h'.elim hf.2.2.1 False.elim) (hc.kept _ hf.2.1)
  -- the facts of the boundary that both returns share
  have asked : ∀ (σ' : RtState) (G : BitVec 64 → Prop) (s' : MachineState),
      RtPost D.rt D.rt.budget γ.rt σ' G s.data s'.data → (∀ q, G q → InRange (gb m0 + 16#64) 8 q) →
      s'.pc = retOf s.data → rspOf s'.data = rspOf s.data + 8#64 → s'.data.df = false →
      Still D t c m0 u s'.data.dmem ∧ Caller k D t c m0 u len sv s'.data.dmem ∧
        Asked k ka kf t m0 (cellAt D c) line len sv nc s' := by
    intro σ' G s' hp hG' hpc hsp hdf
    obtain ⟨k1, k2⟩ := call_same h w.claim a.still.stk h0 w.solid hroom hc hp hr fun q hq => .inl (hG' q hq)
    have hmid : ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 v s'.data :=
      hM.mid.move hp.1.1 hdf fun o h1 h2 => k1 o (by omega) (by omega) (by omega)
    refine ⟨a.still.move (fun q hq => k2 q (.inr (.inl hq))) fun q hq => k2 q (.inr (.inr hq)),
      a.caller.move (own_from (fun o h1 h2 => k1 o (by omega) h2 (by omega)) fun q hq => k2 q (.inr (.inl hq))),
      by rw [hsp, hr], scratchF_congr a.scr (fun q hq => k2 q (.inl hq)) (hlines σ' G s' hp), a.nums, ?_⟩
    rw [hM.ret] at hpc
    rcases hv with ⟨v1, rfl, rfl⟩ | ⟨v1, rfl, rfl, v4⟩
    · exact .inl ⟨v1, hpc, hmid⟩
    · refine .inr ⟨v1, hpc, hmid, v4.move fun i hi => ?_⟩
      rw [ProverAsm.Runtime.add_ofNat_add (gb m0) 24 i]
      exact k1 _ (by omega) (by omega) (by omega)
  have hrdx : (reg s.data .rdx).toNat = 64 * nc.toNat := hM.rdx
  refine hc.posixIn trivial hA0 hn (Nat.le_refl _)
    (.of_sub a.still.pre.2.2.2.2.1 hr (by decide) hM.mid.df) hM.pc (by decide) ?_ hrdx (by omega) ?_ (fun q hq => ?_)
    (fun q hq => ?_) (fun σ' q s' hp _ hax hw _ hal hpc hsp hdf => ?_) fun σ' s' hp hlr hax hpc hsp hdf => ?_
  · rw [hM.rsi]
    rfl
  · rw [hdi]
    show (gb m0 + BitVec.ofNat 64 16).toNat + 8 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ 16 (by omega)]
    omega
  · rw [hdi] at hq
    obtain ⟨o, -, h2, rfl⟩ := hout q hq
    exact .inr (.inl (gb_stk h0 (by omega) (by omega)))
  · rw [hdi] at hq
    obtain ⟨o, h1, h2, rfl⟩ := hout q hq
    exact gb_off_ret h0 hroom hr (by omega) (by omega)
  · rw [hdi] at hp hw
    obtain ⟨a1, a2, a3⟩ := asked σ' _ s' hp (fun _ h' => h') hpc hsp hdf
    have hw8 := ReservePcsSeg.W8.of_wordAt hw
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw8
    rw [hM.rsi] at hal
    rw [htok, hrdx]
    exact hB _ _ (.inr ⟨a1, line, len, sv, nc, a2, a3, .inr ⟨q, rfl, hax, hw8, hal⟩⟩)
  · obtain ⟨a1, a2, a3⟩ := asked σ' _ s' hp (fun _ h' => h'.elim) hpc hsp hdf
    exact hB _ _ (.inr ⟨a1, line, len, sv, nc, a2, a3, .inl ⟨htok, hax, hlr.2⟩⟩)

/-- **The segment from a tile's start**: to the tile's end, to `posix_memalign` for at most `2 * need + 4` lines, or to
`handle_error` if the tile needs `2 ^ 55` lines or more. The next boundary is `B` after the tile's end, `B'` after the
call. -/
theorem start_seg (hp : NativeRustcX64.Placed code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) (b : Base D t c m0 u (γ.tok c.worker) st) (hu : u < c.stop)
    (hc : AtCut k D t c m0 c365 u st ∨ AtCut k D t c m0 c98 u st) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B B' : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hN : ∀ tk s, Nx k D t c m0 (u + 1) tk s → B c m0 (i + 1) tk s)
    (hB : ∀ tk s, Bd2 k ka kf D t c m0 u tk s → B' c m0 (i + 1) tk s) :
    Eventually (jConf D t c m0 γ).tr (fun s => (D.stop s ∧ 2 ^ 55 ≤ t.need) ∨
      SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) s ∨
      ∃ nc, nc ≤ 2 * t.need + 4 ∧
        AlignedIn (D.rt.at γ.rt) 6 (64 * nc) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
          (jWr D True t.ClaimW c m0 γ) s (SegPost D True A t.ClaimW Q n B' c m0 i γ st fun _ => False)) st := by
  obtain ⟨line, r⟩ := b.rest w
  have hx := jctx_ok h r u
  have hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0 :=
    hc.elim (fun ⟨_, ha, _⟩ => ha.word movable_c365) fun ⟨_, ha, _⟩ => ha.word movable_c98
  -- to the tile's start
  have to98 : Eventually (jConf D t c m0 γ).tr (fun s =>
      (∃ g, At2 k (jctx D t c m0 γ.rt line u st.data.dmem).m0 176 (jctx D t c m0 γ.rt line u st.data.dmem).Out
        (Hh (jctx D t c m0 γ.rt line u st.data.dmem)) c98 (PT (jctx D t c m0 γ.rt line u st.data.dmem)) g s
        (rtRel (jctx D t c m0 γ.rt line u st.data.dmem).Rel)) ∧
      SameOutside st.data.dmem s.data.dmem (· = cellAt D c + 32#64)) st := by
    rcases hc with ⟨g, ha, hHG, hV⟩ | ⟨g, ha, hHG, hV⟩
    · exact c365_c98L hp hx (body_in h r.pre.1)
        (cut_at2 b h r hu movable_c365 rfl (j := 9) rfl (by decide) ha hHG hV rfl)
    · exact .done _ ⟨⟨g, cut_at2 b h r hu movable_c98 rfl (j := 14) rfl (by decide) ha hHG hV rfl⟩, fun _ _ => rfl⟩
  have run : Eventually (jConf D t c m0 γ).tr (fun s => TileOut k (jctx D t c m0 γ.rt line u st.data.dmem) s ∨
      (D.stop s ∧ 2 ^ 55 ≤ t.need) ∨ ∃ len sv nc, Asking k ka kf D t c m0 u line len sv nc st.data.dmem s) st :=
    to98.bindR fun s ⟨⟨g, h98⟩, hs⟩ => start_out hp h r b.lo hu rfl h98 (fun _ ho => .inl ho)
      fun l len {_} hIn h1 h2 hm hpc => (ask_run hka hkf h w b r hu hw rfl h98 hs hIn h1 h2 hm hpc).monoR
        fun _ hr => .inr (hr.imp_right fun ⟨sv, nc, a⟩ => ⟨len, sv, nc, a⟩)
  refine Eventually.monoR (run_writes (rt := D.rt.loose) run) fun s ⟨ho, hs⟩ => ?_
  rcases ho with ho | ho | ⟨len, sv, nc, a⟩
  · obtain ⟨hx1, hk⟩ := tile_next b h r hu hw ho hs
    exact .inr (.inl (seg_end h w b.stk hA0 hk hs (hN _ _ hx1) fun he => absurd he hn))
  · exact .inl ho
  · exact .inr (.inr ⟨_, a.top, asked_call h w r.tok hA0 hn hB a hs⟩)

end

end

#guard_axioms ask_run
#guard_axioms asked_call
#guard_axioms start_seg

end ProverX64V3Clmul.Ntt.Transpose
