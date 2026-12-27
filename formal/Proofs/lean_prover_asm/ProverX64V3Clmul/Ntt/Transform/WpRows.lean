module

public import ProverX64V3Clmul.Ntt.Transform.WpAfter
public import ProverAsm.Contract.Commit.Equiv
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# `transform`: the window's rows, pass after pass

`Call.RowsAt s d`: the window holds the codeword's rows before the layers from `s` on (`beforeDeepAt`). `Call.BlockAt
d`: the window's first block holds the message's rows, as the transpose leaves it.

- `Call.TilesAt.block`: the transpose's tiles are the message's rows.
- `Call.WGathered.rows`: a pass from the layer `s` on the pool takes its source (`Call.SrcRows`) to `Call.RowsAt` at the
  layer after its last.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Contract.Commit.Equiv
open ProverAsm.Model.Ntt (AdditiveNtt layers layers_add layers_congr_win)
open LeanVM.Parameters
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- The address of the word `l` of the window's row `r`. -/
def Call.wordAddr (c : Call) (r l : Nat) : BitVec 64 := off c.a.w (8 * (r * c.a.numNtts + l))

/-- **The window holds the rows before the layers from `s` on.** -/
def Call.RowsAt (c : Call) (s : Nat) (d : DataMem) : Prop :=
  ∀ r < c.a.windowRows, ∀ l < c.a.numNtts,
    BytesAt d (c.wordAddr r l) (beforeDeepAt c.a.N c.a.start s c.a.lane (c.a.firstRow + r) l).toBytes

/-- **The window's first block holds the message's rows.** -/
def Call.BlockAt (c : Call) (d : DataMem) : Prop :=
  ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts, BytesAt d (c.wordAddr r l) ((c.a.lane l).getD r 0).toBytes

/-- **The rows that a pass from the layer `s` reads**: the first block (`inP`), for the first layer, or the window. -/
def Call.SrcRows (c : Call) (s : Nat) : Bool → DataMem → Prop
  | true, d => s = c.a.start ∧ c.BlockAt d
  | false, d => c.RowsAt s d

/-- The replicas of the message's rows. -/
def Call.repl (c : Call) : ProverAsm.Model.Ntt.Buf := fun q l => (c.a.lane l).getD (q % 2 ^ (c.a.N - c.a.start)) 0

end

public section

/-- A word of `K` read back from its bytes. -/
theorem lane_of_bytes {d : DataMem} {a : BitVec 64} {v : K} (h : BytesAt d a v.toBytes) :
    K.ofLane (UInt64.ofNat (wordOf d a 8)) = v := by
  have hw : wordOf d a 8 = v.lane.toNat := by
    have h1 : UsizeAt d a v.lane.toNat := by
      refine ⟨v.lane.toNat_lt, ?_⟩
      rw [show v.lane.toNat.toUInt64 = v.lane from UInt64.ofNat_toNat]
      exact h
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2
  rw [hw, UInt64.ofNat_toNat]

section
variable [Kraken.Labels] {c : Call} {s : Nat} {inP : Bool} {d d' : DataMem}

omit [Kraken.Labels] in
/-- The window's words as the model's buffer, from their bytes. -/
theorem Call.winBuf_of {f : ProverAsm.Model.Ntt.Buf} {r l : Nat}
    (h : BytesAt d (c.wordAddr r l) (f (c.a.firstRow + r) l).toBytes) :
    winBuf d c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l = f (c.a.firstRow + r) l := by
  show K.ofLane (UInt64.ofNat (wordOf d (winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l) 8)) = _
  have e : winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l = c.wordAddr r l := by
    unfold winAddr Call.wordAddr
    rw [Nat.add_sub_cancel_left]
  rw [e]
  exact lane_of_bytes h

/-- The rows of the window are blocks of the layer `start`. -/
theorem Pre.window_blocks (hp : Pre c) : 2 ^ (c.a.N - c.a.start) ∣ c.a.firstRow ∧
    2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows ∧ 2 ^ (c.a.N - c.a.start) ≤ c.a.windowRows ∧
    c.a.firstRow + c.a.windowRows ≤ 2 ^ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, h1, hsN, -, hrows, hmod, hdom, -⟩ := hp.pre
  have hw : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows := by
    rcases hrows with h | ⟨h, -⟩
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
  have h0 : 0 < c.a.windowRows := by
    rcases hrows with e | ⟨e, -⟩ <;> rw [e] <;> exact Nat.two_pow_pos _
  exact ⟨Nat.dvd_trans hw (Nat.dvd_of_mod_eq_zero hmod), hw, Nat.le_of_dvd h0 hw, hdom⟩

/-- **The rows before the layers from `s` on** are the layers from `start` to `s` on the replicas. -/
theorem Call.before_eq (hp : Pre c) (hs : c.a.start ≤ s) (hN : s ≤ c.a.N) {r l : Nat} (hr : r < c.a.windowRows) :
    beforeDeepAt c.a.N c.a.start s c.a.lane (c.a.firstRow + r) l =
      layers (AdditiveNtt.standard c.a.N).twiddle c.a.N c.a.start (s - c.a.start) c.repl (c.a.firstRow + r) l := by
  obtain ⟨_, _, -, -, -, -, -, hN63, -⟩ := hp.args
  obtain ⟨-, -, -, hdom⟩ := hp.window_blocks
  exact beforeDeepAt_eq c.a.N c.a.start s hs hN hN63 c.a.lane _ l (by omega)

/-- **The layers of a pass take its source to the rows after them.** -/
theorem Call.SrcRows.layers (h : c.SrcRows s inP d) (hp : Pre c) (hl : c.LayerOk s) {r l : Nat}
    (hr : r < c.a.windowRows) (hln : l < c.a.numNtts) (msg : Array K) :
    gatheredG (c.gpAt s) ((winSrc inP).model msg) (winBuf d c.a.w c.a.numNtts c.a.firstRow) (c.a.firstRow + r) l =
      beforeDeepAt c.a.N c.a.start (s + c.gAt s) c.a.lane (c.a.firstRow + r) l := by
  obtain ⟨hsg, hds, hsN, hG, -, -⟩ := hl.lt hp
  obtain ⟨hf, hw, hle, -⟩ := hp.window_blocks
  have h0 : c.a.start ≤ s := hl.1
  rw [Call.before_eq hp (by omega) (by omega) hr, show s + c.gAt s - c.a.start = s - c.a.start + c.gAt s by omega,
    layers_add, show c.a.start + (s - c.a.start) = s by omega]
  show ProverAsm.Model.Ntt.layers (AdditiveNtt.standard c.a.N).twiddle c.a.N s (c.gAt s) _ _ _ = _
  refine layers_congr_win _ hf hw (L := s) (by omega) (by omega) _ _ l (fun q hq => ?_) _ ⟨by omega, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', q = c.a.firstRow + r' := ⟨q - c.a.firstRow, by have := hq.1; omega⟩
  have hr' : r' < c.a.windowRows := by
    have := hq.2
    omega
  cases inP
  · have hx := h r' hr' l hln
    rw [Call.before_eq hp h0 hsN hr'] at hx
    exact Call.winBuf_of (f := ProverAsm.Model.Ntt.layers (AdditiveNtt.standard c.a.N).twiddle c.a.N c.a.start
      (s - c.a.start) c.repl) hx
  · obtain ⟨rfl, hb⟩ := h
    rw [Nat.sub_self]
    have hB : 0 < 2 ^ (c.a.N - c.a.start) := Nat.two_pow_pos _
    have hj : (c.a.firstRow + r') % 2 ^ (c.a.N - c.a.start) < 2 ^ (c.a.N - c.a.start) := Nat.mod_lt _ hB
    have hx := hb _ hj l hln
    show winBuf d c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + (c.a.firstRow + r') % 2 ^ (c.a.N - c.a.start)) l =
      (c.a.lane l).getD ((c.a.firstRow + r') % 2 ^ (c.a.N - c.a.start)) 0
    refine (Call.winBuf_of (f := fun q l => (c.a.lane l).getD (q - c.a.firstRow) 0) (by
      show BytesAt d _ ((c.a.lane l).getD (c.a.firstRow + _ - c.a.firstRow) 0).toBytes
      rw [Nat.add_sub_cancel_left]
      exact hx)).trans ?_
    show (c.a.lane l).getD (c.a.firstRow + _ - c.a.firstRow) 0 = _
    rw [Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
/-- A word's bytes in memory that keeps the window. -/
theorem Call.word_keep {r l : Nat} {bs : List UInt8} (h8 : bs.length = 8) (hr : r < c.a.windowRows)
    (hl : l < c.a.numNtts) (h : BytesAt d (c.wordAddr r l) bs)
    (hs : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d'.get? (c.a.w + BitVec.ofNat 64 b) =
      d.get? (c.a.w + BitVec.ofNat 64 b)) : BytesAt d' (c.wordAddr r l) bs := by
  intro i hi
  have hx := h i hi
  have hle : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hle
  unfold Call.wordAddr off at hx ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx ⊢
  exact (hs _ (by omega)).trans hx

omit [Kraken.Labels] in
/-- A field element is 8 bytes. -/
theorem lane_length (v : K) : v.toBytes.length = 8 := by
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

omit [Kraken.Labels] in
/-- **The rows in memory that keeps the window.** -/
theorem Call.RowsAt.keep (h : c.RowsAt s d)
    (hs : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d'.get? (c.a.w + BitVec.ofNat 64 b) =
      d.get? (c.a.w + BitVec.ofNat 64 b)) : c.RowsAt s d' :=
  fun r hr l hl => Call.word_keep (lane_length _) hr hl (h r hr l hl) hs

/-- **A pass's source in memory that keeps the window.** -/
theorem Call.SrcRows.keep (h : c.SrcRows s inP d) (hp : Pre c)
    (hs : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d'.get? (c.a.w + BitVec.ofNat 64 b) =
      d.get? (c.a.w + BitVec.ofNat 64 b)) : c.SrcRows s inP d' := by
  cases inP
  · exact Call.RowsAt.keep h hs
  · obtain ⟨h1, h2⟩ := h
    exact ⟨h1, fun r hr l hl => Call.word_keep (lane_length _) (Nat.lt_of_lt_of_le hr hp.window_blocks.2.2.1) hl
      (h2 r hr l hl) hs⟩

omit [Kraken.Labels] in
/-- The bytes read at an address that holds them. -/
theorem bytesOf_at {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 => ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

end

section
variable [Host] {k : Nat} {c : Call} {S s : Nat} {inP : Bool} {it ev tb : BitVec 64} {σ : RtState} {stream : Bool}
  {ls : Nat → BitVec 64 × Nat} {d : DataMem} {s0 m : MachineData} {st : MachineState}

/-- **The transpose's tiles are the message's rows**, in the window's first block. -/
theorem Call.TilesAt.block (h : c.TilesAt d) (hp : Pre c) : c.BlockAt d := by
  intro r hr l hl
  obtain ⟨-, h0, hmod, -, -, -⟩ := Call.tcap_geometry hp
  have hks : KsAt c.m0.dmem c.a.msgPtr c.a.msg := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hks, -⟩ := hp.pre
    exact hks
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, hlen, hnl0, -⟩ := hp.args
  have hle := hp.lanes_le
  have hn := hp.num_pos
  have hB : (2 : Nat) ^ (c.a.N - c.a.start) = c.tcap.rows := rfl
  have h0 : 0 < c.tcap.tileRows := h0
  have hq : r / c.tcap.tileRows < c.tcap.tiles := by
    show r / c.tcap.tileRows < c.tcap.rows / c.tcap.tileRows
    have e : c.tcap.rows / c.tcap.tileRows * c.tcap.tileRows = c.tcap.rows :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    refine (Nat.div_lt_iff_lt_mul h0).mpr ?_
    rw [e, ← hB]
    exact hr
  have hm : r % c.tcap.tileRows < c.tcap.tileRows := Nat.mod_lt _ h0
  have hj : r % c.tcap.tileRows * c.a.numNtts + l < c.tcap.chunk := by
    show r % c.tcap.tileRows * c.a.numNtts + l < c.tcap.tileRows * c.a.numNtts
    have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hm)
    rw [Nat.succ_mul] at this
    omega
  have hr0 : r / c.tcap.tileRows * c.tcap.tileRows + r % c.tcap.tileRows = r := Nat.div_add_mod' r _
  have hx := h _ hq _ hj
  have ea : c.tcap.outAddr (r / c.tcap.tileRows) (r % c.tcap.tileRows * c.a.numNtts + l) = c.wordAddr r l := by
    show c.a.w + BitVec.ofNat 64 (8 * (r / c.tcap.tileRows * (c.tcap.tileRows * c.a.numNtts) +
      (r % c.tcap.tileRows * c.a.numNtts + l))) = c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l))
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, hr0]
  have eb : c.tcap.tileBytes c.m0.dmem (r / c.tcap.tileRows) (r % c.tcap.tileRows * c.a.numNtts + l) =
      ((c.a.lane l).getD r 0).toBytes := by
    have e1 : (r % c.tcap.tileRows * c.a.numNtts + l) % c.a.numNtts = l := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
    have e2 : (r % c.tcap.tileRows * c.a.numNtts + l) / c.a.numNtts = r % c.tcap.tileRows := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hl, Nat.zero_add]
    have eL : (c.a.lane l).getD r 0 = if l < c.a.numNtts - c.a.nLanes then 0 else
        c.a.msg.getD ((c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + r) 0 := by
      unfold TransformArgs.lane laneMsg
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr, Option.getD_some]
    have eI : c.tcap.srcIdx (r / c.tcap.tileRows) (r % c.tcap.tileRows * c.a.numNtts + l) =
        if l < c.a.numNtts - c.a.nLanes then none else some ((c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + r) := by
      show (if (r % c.tcap.tileRows * c.a.numNtts + l) % c.a.numNtts < c.a.numNtts - c.a.nLanes then none else
        some ((c.a.numNtts - 1 - (r % c.tcap.tileRows * c.a.numNtts + l) % c.a.numNtts) * 2 ^ (c.a.N - c.a.start) +
          r / c.tcap.tileRows * c.tcap.tileRows + (r % c.tcap.tileRows * c.a.numNtts + l) / c.a.numNtts)) = _
      rw [e1, e2, Nat.add_assoc, hr0]
    unfold ProverX64V3Clmul.Ntt.Transpose.TCapture.tileBytes
    rw [eI, eL]
    by_cases hpad : l < c.a.numNtts - c.a.nLanes
    · rw [ite_eq_left hpad, ite_eq_left hpad]
      show List.replicate 8 0 = K.toBytes 0
      decide +kernel
    · rw [ite_eq_right hpad, ite_eq_right hpad]
      have hi : (c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + r < c.a.msg.length := by
        rw [hlen]
        have h1 : (c.a.numNtts - 1 - l + 1) * 2 ^ (c.a.N - c.a.start) ≤ c.a.nLanes * 2 ^ (c.a.N - c.a.start) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1
        omega
      exact bytesOf_at (ProverAsm.Commit.X64.Twiddle.KsAt.word hks hi)
  rw [ea, eb] at hx
  exact hx

/-- A byte that the pool's threads may write is one of the pool's bytes at the entry. -/
theorem Pre.lateFree_bytes (hp : Pre c) (hT : 2 ≤ c.T) {q : BitVec 64} (h : LateFree c.σ c.wp c.T c.sc.tbs q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
  rcases h with hx | ⟨i, h0, hi, hx⟩
  · exact late_poolBytes hT hx
  · have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
    rw [po_in (by decide) (by omega)] at hx
    refine .inl (.inl ⟨hT, .inr (.inl ?_)⟩)
    show InRange c.wp (24 * c.T) q
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega

/-- **The rows after a pass**, from the window's bytes: each is the pass's value of the source in the memory `d0`. -/
theorem Call.SrcRows.rows_of {d0 d : DataMem} (hm : c.SrcRows s inP d0) (hp : Pre c) (hl : c.LayerOk s)
    (h : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d.get? (c.a.w + BitVec.ofNat 64 b) =
      some ((gatheredG (c.gpAt s) ((winSrc inP).model #[]) (winBuf d0 c.a.w c.a.numNtts c.a.firstRow)
        (c.a.firstRow + b / 8 / c.a.numNtts) (b / 8 % c.a.numNtts)).toBytes.getD (b % 8) 0)) :
    c.RowsAt (s + c.gAt s) d := by
  intro r hr l hln
  rw [← hm.layers hp hl hr hln #[]]
  have hn := hp.num_pos
  have hle : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hle
  intro i hi
  have h8 : i < 8 := by
    rw [lane_length] at hi
    exact hi
  have hx := h (8 * (r * c.a.numNtts + l) + i) (by omega)
  rw [show (8 * (r * c.a.numNtts + l) + i) / 8 = r * c.a.numNtts + l by omega,
    show (8 * (r * c.a.numNtts + l) + i) % 8 = i by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hln,
    Nat.add_comm (r * c.a.numNtts) l, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hln, Nat.zero_add,
    Nat.add_comm l] at hx
  unfold Call.wordAddr off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- **A byte of the window after the pass**: the pass's layers on the window at `drain`'s entry. -/
theorem Call.WGathered.byte (h : c.WGathered it k S s inP ev tb stream σ ls s0.dmem m st)
    (L : c.LateP it σ ls s0.dmem) (hT : 2 ≤ c.T) (hp : Pre c) (hl : c.LayerOk s) (hin : c.InlShared it)
    (hS : S + drainFrame + 624 ≤ c.S) {b : Nat} (hb : b < 8 * (c.a.windowRows * c.a.numNtts)) :
    st.data.dmem.get? (c.a.w + BitVec.ofNat 64 b) =
      some ((gatheredG (c.gpAt s) ((winSrc inP).model #[]) (winBuf m.dmem c.a.w c.a.numNtts c.a.firstRow)
        (c.a.firstRow + b / 8 / c.a.numNtts) (b / 8 % c.a.numNtts)).toBytes.getD (b % 8) 0) := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', ls', P⟩ := id h.post
  obtain ⟨cs, hcs, hrun⟩ := P.run
  have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (c.a.w + BitVec.ofNat 64 b) :=
    ProverAsm.Runtime.inRange_ofLt hb
  obtain ⟨hng, hst⟩ := hp.window_quiet hin hq
  have hnp := (hp.window_off hin hq).1
  -- the claim that has the byte
  have hstep : 0 < c.stepAt s := Nat.two_pow_pos _
  have ht : (c.wjob s inP ev tb stream).task b < c.stepAt s := by
    rw [GJob.task_win]
    exact Nat.mod_lt _ hstep
  obtain ⟨cl, hcl, h1, h2⟩ := hcs.cover _ (Nat.zero_le _) ht
  have hW : (c.wjob s inP ev tb stream).W cl (c.a.w + BitVec.ofNat 64 b) := ⟨b, hb, rfl, h1, h2⟩
  have e1 := (GJob.runClaims_eff (y := c.wjob s inP ev tb stream) (hl.gp_ok hp) hp.window_nw cs hcs.pairwise m.dmem
    h.win).2 cl hcl _ hW
  have e2 := GJob.eff_win (y := c.wjob s inP ev tb stream) (d0 := m.dmem) (hl.gp_ok hp) hp.window_nw hb h1 h2
  rw [Call.wjob_src] at e2
  refine (hrun _ fun hx => ?_).trans (e1.trans e2)
  rw [E.rdi] at hx
  have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 (c.a.w + BitVec.ofNat 64 b) :=
    fun ho hx => hnp (.inl (.inl ⟨hT, .inl (BarFix.sub hx ho (by decide))⟩))
  rcases hx with hx | (hx | hx | hx) | (⟨i, hi, hx⟩ | hx) | ⟨hx, -⟩
  · exact hst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1
  · exact low (by decide) hx
  · exact low (by decide) hx
  · exact low (by decide) hx
  · obtain ⟨_, _, _, -, -, hI⟩ := hp.inputs hin
    exact (hI _ ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩).2.2.2.1 (cell_region hi hx)
  · exact hnp (hp.lateFree_bytes hT (hx.imp_left fun hx => lateMem_same L.core.threads hx))
  · exact hng (L.gone E hx)

/-- **The rows after a pass on the pool**, `s0` the state at the site's first directive, `d` the memory after the
release of the locks. -/
theorem Call.WGathered.rows (h : c.WGathered it k S s inP ev tb stream σ ls s0.dmem m st)
    (hS0 : PoolSite (winSite s) c it ls σ s0) (L : c.LateP it σ ls s0.dmem) (hp : Pre c) (hl : c.LayerOk s)
    (hin : c.InlShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d)
    (hw : c.SrcRows s inP s0.dmem) : c.RowsAt (s + c.gAt s) d := by
  obtain ⟨_, E⟩ := id h.entry
  have npl : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), ¬ InRange c.pool poolBytes (c.a.w + BitVec.ofNat 64 b) :=
    fun b hb hx => (hp.window_off hin (ProverAsm.Runtime.inRange_ofLt hb)).1 (.inl (.inl ⟨hS0.two, .inl hx⟩))
  have hm : c.SrcRows s inP m.dmem := hw.keep hp fun b hb => E.mem.same _ fun hx => hx.elim
    (fun hx => (hp.window_off hin (ProverAsm.Runtime.inRange_ofLt hb)).2 (hp.fr_stk ((winSite_ok s).inWr hx)))
    (npl b hb)
  exact Call.RowsAt.keep (d := st.data.dmem) (hm.rows_of hp hl fun b hb => h.byte L hS0.two hp hl hin hS hb)
    fun b hb => hrel.far _ (npl b hb)

end

end

#guard_axioms Call.SrcRows.layers
#guard_axioms Call.TilesAt.block
#guard_axioms Call.WGathered.rows

end ProverX64V3Clmul.Ntt.Transform
