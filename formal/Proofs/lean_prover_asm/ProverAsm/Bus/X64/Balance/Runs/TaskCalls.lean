module

public import ProverAsm.Bus.X64.Balance.Runs.Grow
public import ProverAsm.Bus.X64.BalanceCallees.NextHole
public import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Whir.Rec.Kit.Slot
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The calls of the tasks' loop in `leaf::prove_balance`

- `Body.seen_frame`, `Body.seen_own`: what a callee asks of a region in the frame and of a part of a held block.
- `Body.next`: a call of the tasks' `next`, whose result and iterator are in the frame.
- `Body.reserve`: a call of `do_reserve_and_handle` for a full `Vec` in the frame: it grows, or an allocation is refused.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap NotOwned stackRegion)
open ProverAsm.Statement.RawVec
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.BalanceCallees.TasksNext (Gives Bad)

public section

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {n : Nat}

/-- What a callee with `n` bytes of stack asks of a region. -/
structure Fit (σ' : RtState) (m : MachineData) (n : Nat) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  off : OffStack m n r.1 r.2
  own : ∀ q, InRange r.1 r.2 q → ¬ σ'.own q
  got : GotApart r.1 r.2
  map : Mapped m.dmem r.1 r.2

/-- The callee's stack does not wrap. -/
theorem Body.stack_wrap (hE : AtEntry c) (hb : Body c σ' lines own 8 m) (hn : n + 2464 ≤ c.S) : NoWrap (rspOf m - BitVec.ofNat 64 n) (n + 8) := by
  have H := hE.home
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf c.m0).toNat - 2464 := by rw [hb.call.rsp, H.sub (by omega)]
  unfold NoWrap
  rw [sub_nat _ _ (by omega), h2]
  omega

/-- **Bytes of the frame**, for a callee. -/
theorem Body.seen_frame (hE : AtEntry c) (hb : Body c σ' lines own 8 m) (hn : n + 2464 ≤ c.S) {o k : Nat} (hk : 0 < k) (ho : o + k ≤ 2408) :
    Fit σ' m n (bf c.m0 o, k) ∧ ∀ q, InRange (bf c.m0 o) k q → ¬ InRange (balancePs c.m0) 288 q ∧ ¬ InRegions own q ∧ Mine c.S (balancePs c.m0) own c.m0 q := by
  have hA := hE.args
  have hA8 : Args c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 8 :=
    ⟨by have := hA.wrap; omega, fun i hi ↦ hA.map i (by omega), fun i hi ↦ hA.still i (by omega), fun i hi ↦ hA.task i (by omega)⟩
  have h := slot_region (n := n) hE.home hA8 hb.call (by decide) (by omega) (o := o) (k := k) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨⟨hk, ⟨h1, Fragment.apart_of_disjoint hk (by omega) h1 (hb.stack_wrap hE hn) fun q hq ↦ (h4 q hq).1⟩, fun q hq ↦ (h4 q hq).2.2.1, h3, h2⟩, fun q hq ↦ ⟨(h4 q hq).2.1, (h4 q hq).2.2.2.1, (h4 q hq).2.2.2.2.1⟩⟩

/-- **The first bytes of a held block**, for a callee. -/
theorem Body.seen_own (hE : AtEntry c) (hb : Body c σ' lines own 8 m) (hn : n + 2464 ≤ c.S) {b : BitVec 64 × Nat} (hm : b ∈ own) {k : Nat} (hk : 0 < k) (hk' : k ≤ b.2) : Fit σ' m n (b.1, k) := by
  have H := hE.home
  obtain ⟨h1, h2, -⟩ := own_live hb.call hm
  have hsub : ∀ q, InRange b.1 k q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hk'
  have hw : NoWrap b.1 k := by unfold NoWrap at *; omega
  refine ⟨hk, ⟨hw, Fragment.apart_of_disjoint hk (by omega) hw (hb.stack_wrap hE hn) fun q hq hx ↦ ?_⟩, fun q hq ho ↦ hb.call.own_rt hm (hsub q hq) (.inl ho), fun l hl i hi hx ↦ ?_, fun i hi ↦ h1 i (by simp only at hi; omega)⟩
  · exact hb.call.own_stk H hm (hsub q hq) (stk_ret H (hb.call.callee_ret H (by omega) (by omega) hx))
  · exact (got_at hb.call).2.1 b (hb.call.own.live b hm) l hl i hi (hsub _ hx)

/-- Two such regions with no common byte are apart. -/
theorem Fit.apart {r r' : BitVec 64 × Nat} (h : Fit σ' m n r) (h' : Fit σ' m n r') (hd : ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q) : Apart r.1 r.2 r'.1 r'.2 :=
  Fragment.apart_of_disjoint h.pos h'.pos h.off.1 h'.off.1 hd

end

/-! ## The tasks' `next` -/

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call of the tasks' `next`**: the result at `r` and the iterator at `a`, both in the frame; the iterator reads the first bytes of the held blocks `b` and `b'`. -/
theorem Body.next {k' r a : Nat} {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {it : TasksIt} {b b' : BitVec 64 × Nat} (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k') (hE : AtEntry c)
    (hb : Body c σ' lines own 8 st.data) (hS : 2576 ≤ c.S) (hpc : st.pc = Kraken.label! tasksNextLabel) (hdi : reg st.data .rdi = bf c.m0 r) (hsi : reg st.data .rsi = bf c.m0 a) (hr : r + 32 ≤ 2408)
    (ha : a + 152 ≤ 2408) (hra : r + 32 ≤ a ∨ a + 152 ≤ r) (hit : TasksItAt st.data.dmem (bf c.m0 a) shs gs it) (hsh : ∀ sh ∈ shs, sh.1 < 64) (hbad : ¬ Bad shs gs) (h0 : 0 < shs.length)
    (hm : b ∈ own) (hm' : b' ∈ own) (hne : b ≠ b') (e : b.1 = it.sp) (e' : b'.1 = it.gp) (hl : 16 * shs.length ≤ b.2) (hl' : 24 * gs.length ≤ b'.2) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = retOf st.data → Body c σ'' lines own 0 st2.data → Stay c [(r, r + 32), (a, a + 152)] ((balancePs c.m0, 288) :: own) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      Gives shs gs it st2.data.dmem (bf c.m0 r) (bf c.m0 a) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  have hgl : gs.length = shs.length := hit.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := 112) hE (by omega) (o := r) (k := 32) (by decide) hr
  obtain ⟨f2, d2⟩ := hb.seen_frame (n := 112) hE (by omega) (o := a) (k := 152) (by decide) ha
  have f3 := hb.seen_own (n := 112) hE (by omega) hm (k := 16 * shs.length) (by omega) hl
  have f4 := hb.seen_own (n := 112) hE (by omega) hm' (k := 24 * gs.length) (by omega) hl'
  have off_own : ∀ {x : BitVec 64 × Nat} {j : Nat} {q : BitVec 64}, x ∈ own → j ≤ x.2 → InRange x.1 j q → InRegions own q := fun hx hj hq ↦ ⟨_, hx, Nat.lt_of_lt_of_le hq hj⟩
  have frame_off : ∀ q, InRange (bf c.m0 r) 32 q → ¬ InRange (bf c.m0 a) 152 q := fun q hq hq' ↦ by
    have h1 := bf_range hE (by omega) (by omega) hq
    have h2 := bf_range hE (by omega) (by omega) hq'
    omega
  have hregs : Regions σ' st.data 112 [(bf c.m0 r, 32), (bf c.m0 a, 152), (b.1, 16 * shs.length), (b'.1, 24 * gs.length)] := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx' : Fit σ' st.data 112 x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact f1
        · exact f2
        · exact f3
        · exact f4
      refine ⟨hx'.off, fun i hi ↦ hx'.own _ (inRange_lt' hi), hx'.got⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact f1.apart f2 frame_off
        · exact f1.apart f3 fun q hq hq' ↦ (d1 q hq).2.1 (off_own hm hl hq')
        · exact f1.apart f4 fun q hq hq' ↦ (d1 q hq).2.1 (off_own hm' hl' hq')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact f2.apart f3 fun q hq hq' ↦ (d2 q hq).2.1 (off_own hm hl hq')
        · exact f2.apart f4 fun q hq hq' ↦ (d2 q hq).2.1 (off_own hm' hl' hq')
      · obtain rfl := List.mem_singleton.mp hx
        exact f3.apart f4 fun q hq hq' ↦ hne (own_eq hk hm hm' (Nat.lt_of_lt_of_le hq hl) (Nat.lt_of_lt_of_le hq' hl'))
  rw [e, e'] at hregs
  have hrun := ProverAsm.Bus.X64.BalanceCallees.TasksNext.next_safe (rt := c.rt) (S := 112) (σ := σ') (m := st.data) (it := it) hp (Nat.le_refl _) hbad
    ⟨hk.rtPre H (by decide) (by omega), hk.rule H (by decide) (by omega), by rw [hdi]; exact f1.map, by rw [hsi]; exact f2.map, by rw [hsi]; exact hit, hsh, by rw [hdi, hsi]; exact hregs⟩
    ⟨by rw [← e]; exact f3.map, by rw [← e']; exact f4.map⟩
  rw [show (⟨st.data, Kraken.label! tasksNextLabel⟩ : MachineState) = st by rw [← hpc]] at hrun
  refine (eventually_reaches hrun).bind fun st2 ⟨⟨p1, p2, ⟨σ'', hlive, howned, hrt⟩, p4, p5, p6⟩, hs2⟩ ↦ ?_
  rw [hdi, hsi] at hrt p6
  have hG : ∀ q, InRange (bf c.m0 r) 32 q ∨ InRange (bf c.m0 a) 152 q → ¬ InRange (balancePs c.m0) 288 q ∧ ¬ InRegions own q ∧ Mine c.S (balancePs c.m0) own c.m0 q := fun q hq ↦ hq.elim (d1 q) (d2 q)
  have hsp' : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  refine cont σ'' st2 p1 (hb.rtCall (old := []) (new := []) hE (Sr := 112) (by omega) hrt p5 hsp' p4 (fun x ↦ by rw [hlive]; simp) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun q hq ↦ (hG q hq).2.2) (fun q hq ho ↦ ?_)
    (fun _ h ↦ h.elim) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun x hx ↦ .inl ⟨hx, List.not_mem_nil⟩) (own_nodup hk)) ⟨frSame_rt H hE.args hk (by omega) hrt fun o ho hq ↦ ?_, ?_⟩ hrt.1.1 p6 (hs.trans hs2)
  · rcases howned q ho with hx | hx
    · exact (hq.elim (f1.own q) (f2.own q) hx).elim
    · exact (not_none_of_some (hq.elim (mapped_in f1.map) (mapped_in f2.map)) hx).elim
  · have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
    rcases hq with hq | hq
    · have := bf_range hE (by omega) (by omega) hq
      exact ⟨_, List.mem_cons_self, by simp only; omega⟩
    · have := bf_range hE (by omega) (by omega) hq
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only; omega⟩
  · exact ownSame_cons (ps_same_rt H hk (by decide) (by omega) hrt fun q hq hx ↦ (hG q hx).1 hq) (ownSame_rt H hk (by decide) (by omega) hrt (fun _ h ↦ h) fun x hx q hq hx' ↦ (hG q hx').2.1 ⟨x, hx, hq⟩)

/-! ## `do_reserve_and_handle` -/

/-- **A call of `do_reserve_and_handle`** for the `Vec` at `o` in the frame, whose buffer is full: it has room for `n` more, or an allocation was refused. -/
theorem Body.reserve {k k' kf Sr size n o : Nat} {h : VecHdr} {R' : List (BitVec 64 × Nat)} (hj : ∃ calls, leafJobAllocs calls) (hp : Placed ProverX64V3Clmul.Runtime.ReserveCore.code k') (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines (h.block size ++ R') 8 st.data) (hS : Sr + 2592 ≤ c.S) (hpc : st.pc = Kraken.label! coreReserveSym)
    (ho : o + 16 ≤ 2408) (hdi : reg st.data .rdi = bf c.m0 o) (hsi : reg st.data .rsi = h.cap) (hdx : (reg st.data .rdx).toNat = n) (hcx : (reg st.data .rcx).toNat = 8) (hr8 : (reg st.data .r8).toNat = size)
    (hv : RawVecAt st.data.dmem (bf c.m0 o) h) (hsz : 1 < size) (hfit : size * (2 * h.cap.toNat + n + 4) + 8 ≤ 2 ^ 63) (hs : Reaches s0 st)
    (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ σ'' (h' : VecHdr) st2, st2.pc = retOf st.data → Body c σ'' lines (h'.block size ++ R') 0 st2.data → Stay c [(o, o + 16)] ((balancePs c.m0, 288) :: R') st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      RawVecAt st2.data.dmem (bf c.m0 o) h' → h.cap.toNat + n ≤ h'.cap.toNat → size * h'.cap.toNat < 2 ^ 63 → h'.ptr.toNat % 8 = 0 → BytesAt st2.data.dmem h'.ptr (bytesOf st.data.dmem h.ptr (size * h.cap.toNat)) →
      Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := Sr + 128) hE (by omega) (o := o) (k := 16) (by decide) ho
  have hin : ∀ b ∈ h.block size, b ∈ h.block size ++ R' := fun b hb ↦ List.mem_append_left _ hb
  have fb : ∀ b ∈ h.block size, Fit σ' st.data (Sr + 128) b := fun b hx ↦ hb.seen_own hE (by omega) (hin b hx) (own_live hk (hin b hx)).2.2.2.2.1 (Nat.le_refl _)
  have hpre : ReservePreFor size 8 true c.rt (Sr + 128) σ' h st.data := by
    unfold ReservePreFor
    rw [hdi]
    refine ⟨hk.rule H (by decide) (by omega), hk.rtPre H (by decide) (by omega), hv, by rw [hsi], fun b hx ↦ ⟨hk.own.live b (hin b hx), (fb b hx).map, (fb b hx).off.1⟩, fun _ ↦ ⟨hcx, hr8⟩,
      ⟨fun x hx ↦ ?_, ?_⟩, fun q ⟨x, hx, hq⟩ ↦ by obtain rfl := List.mem_singleton.mp hx; exact f1.own q hq, f1.got⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact f1.off.1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb.stack_wrap hE (by omega)
      · exact (fb x hx).off.1
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ (fb x hx).off.2.symm, ?_⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact f1.off.2
        · exact f1.apart (fb x hx) fun q hq hq' ↦ (d1 q hq).2.1 ⟨x, hin x hx, hq'⟩
      · unfold VecHdr.block
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
  have hmax : ProverAsm.Runtime.X64.Reserve.newCap (reg st.data .rsi).toNat (reg st.data .rdx).toNat h.cap.toNat size ≤ 2 * h.cap.toNat + n + 4 := by
    unfold ProverAsm.Runtime.X64.Reserve.newCap
    rw [hsi, hdx]
    split <;> omega
  have hB := Nat.mul_le_mul_left size hmax
  have hc4 : 2 * h.cap.toNat + n + 4 ≤ size * (2 * h.cap.toNat + n + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have hrun := ProverAsm.Runtime.X64.Reserve.reserve_cap_relabel id (by rwa [NativeRustcX64.Sym.map_relabel_id])
    (ProverAsm.Runtime.X64.FinishGrow.fgSpecQ_of_fgSpec (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl (by omega) (by omega) (by decide) σ' h st.data hpre
    (by rw [hsi, hdx]; omega) (by omega)
  rw [show (⟨st.data, Kraken.label! (id coreReserveSym)⟩ : MachineState) = st by rw [id, ← hpc]] at hrun
  refine (eventually_reaches hrun).bind fun st2 ⟨hx, hs2⟩ ↦ ?_
  rcases hx with ⟨p1, p2, p3⟩ | ⟨p1, p2⟩
  · obtain ⟨σ'', h', q1, q2, q3, q4, q5, q6, q7, q8⟩ := hb.grown hE (by omega) ho hdi p3 p2
    rw [hsi] at q5 q8
    rw [hdx] at q5
    exact cont σ'' h' st2 p1 q1 q2 q3 q4 q5.1 q6 q7 q8 (hs.trans hs2)
  · exact .done _ (hR st2 (refused_sub hj reserve_callee hs hpc hs2 (.of_raw p1 p2)))

end

#guard_axioms Body.next
#guard_axioms Body.reserve

end

end ProverAsm.Bus.X64.Balance.CutState
