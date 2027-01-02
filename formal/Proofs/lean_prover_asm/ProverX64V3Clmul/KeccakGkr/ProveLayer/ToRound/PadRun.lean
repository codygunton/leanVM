module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadWalk
import ProverAsm.Heavy

/-!
# A padding row in `prove_layer` (x86-64)

From its loop's head (`4682`) to its end (`4948`), the inlined `RowMaps::rows` writes the row of the block's group `0` (`pad_rows`): `PAt` is what is done after `N` of the `150` output words of a register (run `p` of `32` positions, word `k`: number `3 p + k`). The job is
`Layer.TablePass.BlkJob`, whose `B` is the frame's base, whose `tb` is the tables' place and whose `D` is the row.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ptr0 keepsR keepsR_reg written_bits bitVal)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_mul nv_shl nv_eq nv_not)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass

@[expose] public section

/-- The nibbles' mask in `prove_layer`'s constants. -/
def padMask : Label := ".LCPI228_39"

/-- The registers that the row's code uses. -/
def padClob : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r13]

variable (J : BlkJob)

/-- The job's regions. -/
def pregs [Kraken.Labels] : List (BitVec 64 × Nat) := [(J.B, 12496), (J.src, 102400), (J.tb, 24576), (J.D, 38400), (addrOf padMask, 1)]

/-- The frame's bytes that the code uses. -/
def PTmp (q : BitVec 64) : Prop := ∃ i, (48 ≤ i ∧ i < 144 ∨ 176 ≤ i ∧ i < 208 ∨ 368 ≤ i ∧ i < 432 ∨ 11472 ≤ i ∧ i < 12496) ∧ q = J.B + BitVec.ofNat 64 i

def PWrote (q : BitVec 64) : Prop := PTmp J q ∨ ∃ i < 38400, q = J.D + BitVec.ofNat 64 i

/-- What the code reads besides its frame. -/
structure PIn [Kraken.Labels] (d : DataMem) : Prop where
  src : ∀ w < 12800, WordAt d (J.src + BitVec.ofNat 64 (8 * w)) 8 (J.blk w)
  tab : ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt d (J.tb + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (J.mats t o) i)
  mask : d.get? (addrOf padMask) = some 15

/-- **After `N` registers of output words**, from `s0`. -/
structure PAt (s0 : MachineData) (N : Nat) (m : MachineData) : Prop where
  regs : ∀ r, padClob.contains r = false → reg m r = reg s0 r
  df : m.df = s0.df
  kept : Kept s0.dmem m.dmem
  same : SameOutside s0.dmem m.dmem (PWrote J)
  out : ∀ k < 3, ∀ j < 1600, ∀ r < 8, 3 * (j / 32) + k < N → m.dmem.get? (J.D + BitVec.ofNat 64 (12800 * k + 8 * j + r)) = some (UInt8.ofNat (J.byte 0 k j r))

/-- The input bytes of the positions from `32 p`, transposed in the frame. -/
def PSplit (p : Nat) (d : DataMem) : Prop := ∀ t < 32, ∀ n < 32, d.get? (J.B + BitVec.ofNat 64 (11472 + 32 * t + n)) = some (UInt8.ofNat (groupByte J.blk (32 * p + n) 0 t))

end

public section

/-- **Bytes of a word with known bits.** -/
theorem bitsAt_byte [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat} {f : Nat → SlotSlices.Bit} (h : bitsAt S r o f = true) {b : BitVec 64 × Nat} (hb : env.regions[r]? = some b) (ho : o + 8 ≤ b.2) {i : Nat}
    (hi : i < 8) : ∃ y : UInt8, m.dmem.get? (b.1 + BitVec.ofNat 64 (o + i)) = some y ∧ ∀ u < 8, y.toNat.testBit u = bitVal env (f (8 * i + u)) := by
  unfold bitsAt at h
  split at h
  · rename_i v _ _
    rw [Bool.and_eq_true] at h
    have hw := hm.bytesAt_write (r := r) (b := b.1) (sz := b.2) hb ho (ProverX64V3Clmul.Runtime.wroteAt_get h.1) i (by simpa using hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
    refine ⟨_, hw, fun u hu ↦ ?_⟩
    have := bnx_sound (env := env) 64 v (8 * i + u) _ (by omega) (beq_iff_eq.1 (List.all_eq_true.1 h.2 (8 * i + u) (List.mem_range.2 (by omega))))
    rw [show bitVal env (f (8 * i + u)) = SlotSlices.xval env [f (8 * i + u)] by simp [SlotSlices.xval], ← this]
    simp only [List.getElem_map, List.getElem_range, NativeRustcX64.Sym.byteOf, UInt8.toNat_ofNat']
    rw [show (2 : Nat) ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    simp [hu, Nat.add_comm]
  · cases h

/-! ## What stays -/

section
variable [Kraken.Labels] {J : BlkJob} {Rd Wr : BitVec 64 → Prop} {s0 m m' : MachineData} {N : Nat}

theorem p_apart (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ [(J.src, 102400), (J.tb, 24576), (addrOf padMask, 1)]) : ∀ i < n, ¬PWrote J (b + BitVec.ofNat 64 i) := fun i hi hw ↦ by
  obtain ⟨z, hz⟩ : ∃ z, (z = 1 ∨ z = 2 ∨ z = 4) ∧ (pregs J)[z]? = some (b, n) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h <;> cases h
    · exact ⟨1, .inl rfl, rfl⟩
    · exact ⟨2, .inr (.inl rfl), rfl⟩
    · exact ⟨4, .inr (.inr rfl), rfl⟩
  have a0 := ((W.ro 0 _ rfl).resolve_left (by decide)).2 z _ (by omega) hz.2
  have a3 := ((W.ro 3 _ rfl).resolve_left (by decide)).2 z _ (by omega) hz.2
  have n0 := (W.each (J.B, 12496) (by simp [pregs])).2.1
  have n3 := (W.each (J.D, 38400) (by simp [pregs])).2.1
  have nz := (W.each _ (List.mem_of_getElem? hz.2)).2.1
  unfold NoWrap at n0 n3 nz
  unfold Apart at a0 a3
  dsimp only at n0 n3 nz a0 a3
  rcases hw with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ <;>
  · have e := congrArg BitVec.toNat e
    rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
    omega

theorem PAt.read (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hA : PAt J s0 N m) (h : PIn J s0.dmem) : PIn J m.dmem where
  src w hw := (h.src w hw).of_agree fun i hi ↦ by rw [add_off]; exact hA.same _ (p_apart W (n := 102400) (by simp) _ (by omega))
  tab t ht o ho i hi := (h.tab t ht o ho i hi).of_agree fun j hj ↦ by rw [add_off]; exact hA.same _ (p_apart W (n := 24576) (by simp) _ (by omega))
  mask := by
    have := hA.same _ (p_apart W (b := addrOf padMask) (n := 1) (by simp) 0 (by decide))
    rw [show addrOf padMask + BitVec.ofNat 64 0 = addrOf padMask from BitVec.add_zero _] at this
    exact this.trans h.mask

theorem p_tmp_row (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) {q : BitVec 64} (h : PTmp J q) : ∀ i < 38400, q ≠ J.D + BitVec.ofNat 64 i := fun i hi e ↦ by
  obtain ⟨j, hj, e'⟩ := h
  have a0 := ((W.ro 0 _ rfl).resolve_left (by decide)).2 3 _ (by decide) rfl
  have n0 := (W.each (J.B, 12496) (by simp [pregs])).2.1
  have n3 := (W.each (J.D, 38400) (by simp [pregs])).2.1
  unfold NoWrap at n0 n3
  unfold Apart at a0
  dsimp only at n0 n3 a0
  have e := congrArg BitVec.toNat (e'.symm.trans e)
  rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
  omega

theorem PAt.step (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hA : PAt J s0 N m) (hr : ∀ r, padClob.contains r = false → reg m' r = reg m r) (hd : m'.df = m.df) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (PTmp J)) :
    PAt J s0 N m' where
  regs r h := (hr r h).trans (hA.regs r h)
  df := hd.trans hA.df
  kept q hq := hk q (hA.kept q hq)
  same q hq := (hs q fun h ↦ hq (.inl h)).trans (hA.same q hq)
  out k hk' j hj r hr' hN := (hs _ fun h' ↦ p_tmp_row W h' _ (by omega) rfl).trans (hA.out k hk' j hj r hr' hN)

theorem PAt.win (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hA : PAt J s0 N m) {cs : List (Nat × Nat × Nat)} {ro' : List Nat} (hc : CutOk (pregs J) [1, 2, 4] cs ro') : Win Rd Wr m.dmem (cs.map (cutR (pregs J))) ro' := win_cut W hA.kept hc

/-- A walk that writes nothing leaves the memory. -/
theorem PAt.quiet {st : MachineState} {m' : MachineData} (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hA : PAt J s0 N st.data) {rs : List (BitVec 64 × Nat)} {ro : List Nat} (W1 : Win Rd Wr st.data.dmem rs ro) {S : SState}
    (h1 : Match (wenv st.data rs ro 0) S m') (hw : writesWithin S [] = true) {L : List Reg64} (hL : keepsR S L = true) (hs : ∀ r, padClob.contains r = false → L.contains r = false) :
    PAt J s0 N m' ∧ (∀ q, m'.dmem.get? q = st.data.dmem.get? q) ∧ ∀ r, L.contains r = false → reg m' r = reg st.data r := by
  have same : ∀ q, m'.dmem.get? q = st.data.dmem.get? q := fun q ↦ Win.byte W1.wf h1 hw fun _ h ↦ absurd h List.not_mem_nil
  have rg : ∀ r, L.contains r = false → reg m' r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg hL hr)
  exact ⟨hA.step W (fun r hr ↦ rg r (hs r hr)) h1.df (h1.kept_ro W1.wf) fun q _ ↦ same q, same, rg⟩

omit [Kraken.Labels] in
theorem PSplit.keep {p : Nat} {d d' : DataMem} (hS : PSplit J p d) (hd : ∀ i < 12496, 11472 ≤ i → d'.get? (J.B + BitVec.ofNat 64 i) = d.get? (J.B + BitVec.ofNat 64 i)) : PSplit J p d' := fun t ht n hn ↦
  (hd _ (by omega) (by omega)).trans (hS t ht n hn)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {J : BlkJob} {s0 : MachineData}

/-- The registers that hold for the whole of the row. -/
structure PBase (J : BlkJob) (s0 : MachineData) : Prop where
  rsp : reg s0 .rsp = J.B + 16#64
  rbx : reg s0 .rbx = J.D
  r12 : reg s0 .r12 = J.tb + 240#64
  al : J.B.toNat % 32 = 16

/-- The registers between the words of a run. -/
structure PWord (J : BlkJob) (s0 : MachineData) (p w : Nat) (m : MachineData) : Prop where
  at_ : PAt J s0 (3 * p + w) m
  rax : reg m .rax = BitVec.ofNat 64 p
  r13 : reg m .r13 = J.src + BitVec.ofNat 64 (2048 * p + 1984)
  rcx : reg m .rcx = J.D + BitVec.ofNat 64 (256 * p)
  rdx : reg m .rdx = J.tb + BitVec.ofNat 64 (240 + 256 * w)
  rsi : reg m .rsi = BitVec.ofNat 64 w
  split : PSplit J p m.dmem
  mask : Mask m

/-- Before word `w` of run `p`, or after the last. -/
def PWordPc (J : BlkJob) (k : Nat) (s0 : MachineData) (p w : Nat) (st : MachineState) : Prop := PWord J s0 p w st.data ∧ st.pc = Host.addrOf (k + if w = 3 then 4944 else 4830)

/-- Before input byte `T` of word `w`, or after the last. -/
structure PMap (J : BlkJob) (k : Nat) (s0 : MachineData) (p w T : Nat) (st : MachineState) : Prop where
  at_ : PWord J s0 p w st.data
  pc : st.pc = Host.addrOf (k + if T = 32 then 4899 else 4842)
  rdi : reg st.data .rdi = J.tb + BitVec.ofNat 64 (240 + 256 * w + 768 * T)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (32 * T)
  sums : J.Sums p 0 w T st.data

/-- Before run `p`, or after the last. -/
structure PRun (J : BlkJob) (k : Nat) (s0 : MachineData) (p : Nat) (st : MachineState) : Prop where
  at_ : PAt J s0 (3 * p) st.data
  pc : st.pc = Host.addrOf (k + if p = 50 then 4948 else 4682)
  rax : reg st.data .rax = BitVec.ofNat 64 p
  r13 : reg st.data .r13 = J.src + BitVec.ofNat 64 (2048 * p + 1984)

theorem paOk {p : Nat} (hp : p < 50) : CutOk (pregs J) [1, 2, 4] [(0, 0, 12496), (1, 2048 * p, 2048), (4, 0, 1)] [1, 2] := by
  refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [pregs]; omega
  · rcases i with _ | _ | _ | i
    · cases hi
      refine ⟨by decide, fun j c' hj hj' ↦ ?_⟩
      rcases j with _ | _ | _ | j <;> cases hj' <;> first | exact absurd rfl hj | (dsimp only; omega)
    · exact absurd (by decide) hr
    · exact absurd (by decide) hr
    · cases hi

seal paE in
/-- **The transpose of a run** (`4682` to `4830`). -/
theorem p_split (hpl : Placed code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hI : PIn J s0.dmem) (hB : PBase J s0) {p : Nat} (hp : p < 50) {st : MachineState} (H : PRun J k s0 p st) :
    Eventually tr (PWordPc J k s0 p 0) st := by
  have W1 := H.at_.win W (paOk (J := J) hp)
  have hI' := H.at_.read W hI
  have nB : J.B.toNat + 12496 ≤ 2 ^ 64 := (W.each (J.B, 12496) (by simp [pregs])).2.1
  have hal := hB.al
  let E := wenv st.data ([(0, 0, 12496), (1, 2048 * p, 2048), (4, 0, 1)].map (cutR (pregs J))) [1, 2] 0
  have b0 : E.base 0 = J.B := BitVec.add_zero _
  have b1 : E.base 1 = J.src + BitVec.ofNat 64 (2048 * p) := rfl
  have b2 : E.base 2 = addrOf padMask := BitVec.add_zero _
  have rsp : reg st.data .rsp = J.B + 16#64 := (H.at_.regs .rsp (by decide)).trans hB.rsp
  have hm : Match E paS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ trivial ⟨b2, trivial⟩ (allOf_of_forall fun x hx ↦ ?_) ⟨?_, ?_, ?_, trivial⟩
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have h2 : ∀ o ∈ paL, o % 32 = 16 ∧ o < 12496 := by decide
      obtain ⟨h1, h2⟩ := h2 o ho
      exact al_fact b0 (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    · show reg st.data .rsp = E.base 0 + _; rw [b0, rsp]; rfl
    · show reg st.data .r13 = E.base 1 + _
      rw [b1, H.r13, show BitVec.ofInt 64 1984 = BitVec.ofNat 64 1984 from rfl, add_off]
    · show BitVec.ofNat 64 16 + reg st.data .r13 = E.base 1 + _
      rw [b1, H.r13, show BitVec.ofInt 64 2000 = BitVec.ofNat 64 2000 from rfl, add_off, BitVec.add_comm, add_off]
  refine Win.walk hl hpl pa_run (ret := 0) W1 (by rw [H.pc, ite_eq_right (by omega)]) hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  replace h1 : Match E paE s.data := h1
  have rg : ∀ r, [Reg64.rcx, .rdx, .rsi].contains r = false → reg s.data r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg p_keeps.1 hr)
  have by_ : SameOutside st.data.dmem s.data.dmem (PTmp J) := fun q hq ↦
    Win.byte W1.wf h1 pa_writes fun z hz b n hg i h1 h2 e ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> cases hg <;> dsimp only at h1 h2 <;> exact hq ⟨i, by omega, e.trans ((add_off _ _ _).trans (by rw [Nat.zero_add]; rfl))⟩
  refine ⟨⟨H.at_.step W (fun r hr ↦ rg r ?_) h1.df (h1.kept_ro W1.wf) by_, (rg _ (by decide)).trans H.rax, (rg _ (by decide)).trans H.r13, ?_, ?_, h1.regs .rsi _ pa_regs.2.2, fun t ht n hn ↦ ?_, ?_⟩, h3⟩
  · revert hr; cases r <;> decide
  · refine (h1.regs .rcx _ pa_regs.1).trans ?_
    rw [ev_ad, nv_shl (show (Sym.reg .rax).eval E = _ from H.rax) (by decide), show (Sym.reg .rbx).eval E = _ from (H.at_.regs .rbx (by decide)).trans hB.rbx]
    exact at_eq _ (by omega)
  · exact (h1.regs .rdx _ pa_regs.2.1).trans ((H.at_.regs .r12 (by decide)).trans hB.r12)
  · obtain ⟨y, hy, hb⟩ := bitsAt_byte h1 (List.all_eq_true.1 pa_sym (4 * t + n / 8) (List.mem_range.2 (by omega))) (b := ((J.B + BitVec.ofNat 64 0), 12496)) rfl (by show 11472 + 8 * (4 * t + n / 8) + 8 ≤ 12496; omega) (i := n % 8) (Nat.mod_lt _ (by decide))
    dsimp only at hy
    rw [add_off, show 0 + (11472 + 8 * (4 * t + n / 8) + n % 8) = 11472 + 32 * t + n by omega] at hy
    refine hy.trans (congrArg some (UInt8.toNat_inj.1 (Nat.eq_of_testBit_eq fun b ↦ ?_)))
    have hlt : groupByte J.blk (32 * p + n) 0 t < 256 := groupByte_lt _ _ _ _
    rw [UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hlt]
    by_cases hb8 : b < 8
    · rw [hb b hb8, show (4 * t + n / 8) % 4 = n / 8 by omega, show (4 * t + n / 8) / 4 = t by omega]
      have hw := hI'.src (8 * (32 * p + n) + 4 * 0 + t / 8) (by omega)
      have hld : (Sym.load 1 (64 * (8 * (n / 8) + (8 * (n % 8) + b) / 8) + t / 8 * 8) 8).eval E = BitVec.ofNat 64 (J.blk (8 * (32 * p + n) + 4 * 0 + t / 8)) :=
        SlotSlices.ld b1 (by rw [add_off, show 2048 * p + (64 * (8 * (n / 8) + (8 * (n % 8) + b) / 8) + t / 8 * 8) = 8 * (8 * (32 * p + n) + 4 * 0 + t / 8) by omega]; exact hw)
      show BitVec.getLsbD (Sym.eval E _) _ = _
      rw [hld, SlotSlices.lit_bit (by omega), groupByte, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      rw [show 8 * (t % 8) + b = 8 * (t % 8) + (8 * (n % 8) + b) % 8 by omega]
      simp [hb8]
    · have z : ∀ x, x < 256 → x.testBit b = false := fun x hx ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
      rw [z _ y.toNat_lt, z _ hlt]
  · refine .of (env := wenv st.data [] [] 0) fun j hj ↦ ?_
    rw [h1.vregs .mm12 _ pa_mask j hj, vlaneAt_mkLanes, vlaneAt_mkLanes]
    split
    · have hb : (Sym.load 2 0 1).eval E = 15#64 := by
        show Env.load _ 2 0 1 = _
        simp only [Env.load, List.range_one, List.map_cons, List.map_nil]
        rw [show E.base 2 + BitVec.ofNat 64 (0 + 0) = addrOf padMask from b2 ▸ BitVec.add_zero _, show E.mem0 = st.data.dmem from rfl, hI'.mask]
        decide
      have h : E.load 2 0 1 = 15#64 := hb
      simp only [rep8, eval_mkBin, Sym.eval, h]
      decide
    · rfl

theorem pmOk {w T : Nat} (hw : w < 3) (hT : T < 32) : CutOk (pregs J) [1, 2, 4] [(0, 0, 12496), (0, 11472 + 32 * T, 32), (2, 768 * T + 256 * w, 256)] [0, 1, 2] := by
  refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [pregs] <;> omega
  · rcases i with _ | _ | _ | i <;> first | exact absurd (by decide) hr | cases hi

/-- **An input byte's maps.** -/
theorem p_map (hpl : Placed code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hI : PIn J s0.dmem) (hB : PBase J s0) {p w : Nat} (hw : w < 3) (T : Nat) (hT : T < 32) (st : MachineState) (H : PMap J k s0 p w T st) :
    Eventually tr (PMap J k s0 p w (T + 1)) st := by
  have W1 := H.at_.at_.win W (pmOk (J := J) hw hT)
  have hI' := H.at_.at_.read W hI
  have nB : J.B.toNat + 12496 ≤ 2 ^ 64 := (W.each (J.B, 12496) (by simp [pregs])).2.1
  have hal := hB.al
  let E := wenv st.data ([(0, 0, 12496), (0, 11472 + 32 * T, 32), (2, 768 * T + 256 * w, 256)].map (cutR (pregs J))) [0, 1, 2] 0
  have b0 : E.base 0 = J.B := BitVec.add_zero _
  have b1 : E.base 1 = J.B + BitVec.ofNat 64 (11472 + 32 * T) := rfl
  have b2 : E.base 2 = J.tb + BitVec.ofNat 64 (768 * T + 256 * w) := rfl
  have rsp : reg st.data .rsp = J.B + 16#64 := (H.at_.at_.regs .rsp (by decide)).trans hB.rsp
  have hm0 : Match E (initRo [0, 1, 2] [12496, 32, 256] [] [] [alignFact 1 32] [(.reg .rsp, 0, 16), (.reg .rdi, 2, 240), (ad (.reg .rsp) (.reg .r8), 1, -11456)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    · refine al_fact (o := 0) b1 ?_
      rw [add_off, Sym.toNat_add_ofNat _ _ (by omega)]; omega
    · show reg st.data .rsp = E.base 0 + _; rw [b0, rsp]; rfl
    · show reg st.data .rdi = E.base 2 + _
      rw [b2, H.rdi, show BitVec.ofInt 64 240 = BitVec.ofNat 64 240 from rfl, add_off]; congr 2; omega
    · show reg st.data .rsp + reg st.data .r8 = E.base 1 + _
      rw [b1, rsp, H.r8, show BitVec.ofInt 64 (-11456) = -(11456#64) from rfl]
      rw [show J.B + 16#64 + BitVec.ofNat 64 (32 * T) = J.B + BitVec.ofNat 64 (16 + 32 * T) from add_off _ _ _, BitVec.ofNat_add, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (32 * T) = z
      generalize J.B = b
      bv_omega
  have hm : Match E pmS st.data := (match_acc rfl hm0).withVReg .mm12 H.at_.mask.vecOk
  have r8e : (ad (.lit 32) (.reg .r8)).eval E = BitVec.ofNat 64 (32 * (T + 1)) := by
    rw [ad, nv_add (nv_lit 32) (show (Sym.reg .r8).eval E = _ from H.r8)]; congr 1; omega
  have hex : pmC.eval E = decide (¬T + 1 = 32) := nv_not ((nv_eq r8e (nv_lit 1024) (by omega) (by decide)).trans (decide_eq_decide.2 (by omega)))
  refine (execB_go hpl (i := 4842) (n := 57) (by decide +kernel) (by decide) pm_exec W1.wf nofun hl (fun r b n hb i hi ↦ (W1.each _ (List.mem_of_getElem? hb)).2.2 i hi)
    (fun r b n hb hr i hi ↦ ((W1.ro r _ hb).resolve_left hr).1 i hi) (by rw [H.pc, ite_eq_right (by omega)]) hm).monoR fun s ⟨h1, h3⟩ ↦ ?_
  obtain ⟨A1, same, rg⟩ := H.at_.at_.quiet W W1 h1 (by unfold writesWithin; rw [pm_writes]; rfl) p_keeps.2.2.1 (by intro r; cases r <;> decide)
  refine ⟨⟨A1, (rg _ (by decide)).trans H.at_.rax, (rg _ (by decide)).trans H.at_.r13, (rg _ (by decide)).trans H.at_.rcx, (rg _ (by decide)).trans H.at_.rdx, (rg _ (by decide)).trans H.at_.rsi, H.at_.split.keep fun i _ _ ↦ same _, .of (h1.vregs .mm12 _ pm_mask)⟩,
    ?_, ?_, (h1.regs .r8 _ pm_regs.2).trans r8e, fun r hr n hn ↦ ?_⟩
  · have h3 : s.pc = if pmC.eval E then Kraken.Labels.label! pmLbl else Host.addrOf (k + 4899) := h3
    rw [h3, hex]
    by_cases he : T + 1 = 32
    · simp [he]
    · simp only [he, not_false_eq_true, decide_true, ↓reduceIte]; exact hpl.label pm_lbl
  · refine (h1.regs .rdi _ pm_regs.1).trans ((ev_ad_lit _ H.rdi).trans ?_)
    rw [add_off]; exact at_eq _ (by omega)
  · have hy := H.at_.split T hT n hn
    have e := acc_byte (env := E) (r := r) (n := n) (y := groupByte J.blk (32 * p + n) 0 T) hn b1 b2 (T := nibbleTable (J.mats T (8 * w + r))) (fun i _ ↦ nibbleTable_lt _ i) (groupByte_lt _ _ _ _) (by rw [add_off]; exact hy) fun i hi ↦ by
      have := (hI'.tab T hT (8 * w + r) (by omega) i hi).get? (i := 0) (by decide)
      rw [add_off] at this ⊢
      rw [show 768 * T + 256 * w + (32 * r + i) = 768 * T + 32 * (8 * w + r) + i + 0 by omega]
      rw [Nat.pow_zero, Nat.div_one] at this
      exact this
    have v := h1.vregs (accReg r) _ (pm_sym r hr) (n / 8) (by show 64 * (n / 8) < 512; omega)
    unfold vb
    rw [v]
    refine e.trans ?_
    rw [show lb (lane64 (E.zmms (accReg r)) (n / 8)) (n % 8) = vb st.data (accReg r) n from rfl, H.sums r hr n hn, BlkJob.part, BlkJob.part, List.range_succ, List.foldl_append]
    rfl

/-- **The sums set to zero** (`4830` to `4842`). -/
theorem p_zero (hpl : Placed code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) {p w : Nat} (hw : w < 3) {st : MachineState} (H : PWordPc J k s0 p w st) : Eventually tr (PMap J k s0 p w 0) st := by
  obtain ⟨H, hpc⟩ := H
  have hm : Match (wenv st.data [] [] 0) pbS st.data := (show Match _ (initRo [] []) st.data from match_ofMachine_ro trivial trivial trivial trivial trivial).withVReg .mm12 H.mask.vecOk
  refine Win.walk hl hpl wPb (ret := 0) winNil (by rw [hpc, ite_eq_right (by omega)]) hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨A1, same, rg⟩ := H.at_.quiet W winNil h1 p_quiet.1 p_keeps.2.1 (by intro r; cases r <;> decide)
  refine ⟨⟨A1, (rg _ (by decide)).trans H.rax, (rg _ (by decide)).trans H.r13, (rg _ (by decide)).trans H.rcx, (rg _ (by decide)).trans H.rdx, (rg _ (by decide)).trans H.rsi, H.split.keep fun i _ _ ↦ same _, .of (h1.vregs .mm12 _ pb_mask)⟩, h3,
    (h1.regs .rdi _ pb_regs.1).trans H.rdx, h1.regs .r8 _ pb_regs.2, fun r hr n hn ↦ ?_⟩
  unfold vb
  rw [h1.vregs _ _ (pb_acc r hr) (n / 8) (by show 64 * (n / 8) < 512; omega)]
  have e : vlaneAt [.lit 0, .lit 0] (n / 8) = .lit 0 := by
    rcases (by omega : n / 8 = 0 ∨ n / 8 = 1 ∨ n / 8 = 2 ∨ n / 8 = 3) with e | e | e | e <;> rw [e] <;> rfl
  rw [e]
  show 0 / 2 ^ (8 * (n % 8)) % 256 = _
  rw [Nat.zero_div]; rfl

/-- **The eight sums are the row's words** (`4899` to the next word). -/
theorem p_words (hpl : Placed code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) {p w : Nat} (hp : p < 50) (hw : w < 3) {st : MachineState} (H : PMap J k s0 p w 32 st) : Eventually tr (PWordPc J k s0 p (w + 1)) st := by
  have hc : CutOk (pregs J) [1, 2, 4] [(3, 12800 * w + 256 * p, 256)] [] := by
    refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hc
      simp [pregs]; omega
    · rcases i with _ | i <;> cases hi
      refine ⟨by show 3 ∉ _; decide, fun j c' hj hj' ↦ ?_⟩
      rcases j with _ | j <;> cases hj'
      exact absurd rfl hj
  have W1 := H.at_.at_.win W hc
  let E := wenv st.data ([(3, 12800 * w + 256 * p, 256)].map (cutR (pregs J))) [] 0
  have b0 : E.base 0 = J.D + BitVec.ofNat 64 (12800 * w + 256 * p) := rfl
  have nD : J.D.toNat + 38400 ≤ 2 ^ 64 := (W.each (J.D, 38400) (by simp [pregs])).2.1
  have hm : Match E pwS st.data := by
    refine (match_acc rfl (show Match E (initRo [] [256] [] [] [] [(ad (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 12800)), 0, 0)]) st.data from
      match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩)).withVReg .mm12 H.at_.mask.vecOk
    show reg st.data .rcx + (Sym.bin .mul .W64 (.reg .rsi) (.lit 12800)).eval E = E.base 0 + _
    rw [b0, ptr0, H.at_.rcx, nv_mul (show (Sym.reg .rsi).eval E = _ from H.at_.rsi) 12800, add_off]
    exact at_eq _ (by omega)
  have rsie : (Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval E = BitVec.ofNat 64 (w + 1) := nv_add (show (Sym.reg .rsi).eval E = _ from H.at_.rsi) (nv_lit 1)
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.lit 3)).eval E = decide (w + 1 = 3) := nv_eq rsie (nv_lit 3) (by omega) (by decide)
  have post : ∀ {s : MachineState}, Match E wPw.S0 s.data → PWord J s0 p (w + 1) s.data := fun {s} h1 ↦ by
    have rg : ∀ r, [Reg64.rsi, .rdi, .rdx].contains r = false → reg s.data r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg p_keeps.2.2.2.1 hr)
    have by_ : ∀ q, (∀ i < 256, q ≠ J.D + BitVec.ofNat 64 (12800 * w + 256 * p + i)) → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      Win.byte W1.wf h1 pw_writes fun z hz b n hg i h1 h2 e ↦ by
        obtain rfl := List.mem_singleton.1 hz
        cases hg
        exact hq i h2 (e.trans (add_off _ _ _))
    refine ⟨⟨fun r hr ↦ (rg r ?_).trans (H.at_.at_.regs r hr), h1.df.trans H.at_.at_.df, fun q hq ↦ h1.kept_ro W1.wf q (H.at_.at_.kept q hq),
      fun q hq ↦ (by_ q fun i hi e ↦ hq (.inr ⟨_, by omega, e⟩)).trans (H.at_.at_.same q hq), fun k' hk' j hj r hr hN ↦ ?_⟩,
      (rg _ (by decide)).trans H.at_.rax, (rg _ (by decide)).trans H.at_.r13, (rg _ (by decide)).trans H.at_.rcx, ?_, (h1.regs .rsi _ pw_regs.1).trans rsie, H.at_.split.keep fun i h1 h2 ↦ by_ _ fun i' hi' e ↦ ?_, .of (h1.vregs .mm12 _ pw_mask)⟩
    · revert hr; cases r <;> decide
    · by_cases hlt : 3 * (j / 32) + k' < 3 * p + w
      · refine (by_ _ fun i hi e ↦ ?_).trans (H.at_.at_.out k' hk' j hj r hr hlt)
        have e := congrArg BitVec.toNat e
        rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
        omega
      · obtain ⟨rfl, hj2⟩ : k' = w ∧ j / 32 = p := by omega
        obtain ⟨n, hn, rfl⟩ : ∃ n < 32, j = 32 * p + n := ⟨j % 32, Nat.mod_lt _ (by decide), by omega⟩
        obtain ⟨y, hy, hb⟩ := written_bits h1 (r := 0) (n := 256) rfl (by decide) pw_sym (o := 8 * n + r) (by omega)
        rw [show J.D + BitVec.ofNat 64 (12800 * k' + 8 * (32 * p + n) + r) = J.D + BitVec.ofNat 64 (12800 * k' + 256 * p) + BitVec.ofNat 64 (8 * n + r) by rw [add_off]; exact at_eq _ (by omega)]
        refine hy.trans (congrArg some ?_)
        have hS : vb st.data (accReg r) n = J.byte 0 k' (32 * p + n) r := H.sums r hr n hn
        have hlt : vb st.data (accReg r) n < 256 := lb_lt _ _
        refine UInt8.toNat_inj.1 (Nat.eq_of_testBit_eq fun b ↦ ?_)
        rw [← hS, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hlt]
        by_cases hb8 : b < 8
        · rw [hb b hb8, show (8 * n + r) / 8 = n by omega, show (8 * n + r) % 8 = r by omega, show (8 * r + b) / 8 = r by omega, show (8 * r + b) % 8 = b by omega]
          unfold vb
          rw [lb_bit _ _ hb8]; rfl
        · have z : ∀ x, x < 256 → x.testBit b = false := fun x hx ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
          rw [z _ y.toNat_lt, z _ hlt]
    · refine (h1.regs .rdx _ pw_regs.2).trans ((ev_ad_lit _ H.at_.rdx).trans ?_)
      rw [add_off]; exact at_eq _ (by omega)
    · exact absurd e (p_tmp_row W ⟨i, by omega, rfl⟩ _ (by omega))
  refine Win.walk hl hpl wPw (ret := 0) W1 (by rw [H.pc]; rfl) hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨post h1, ?_⟩, fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨post h1, ?_⟩, trivial⟩
  · rw [ite_eq_right (of_decide_eq_true ((nv_not hex).symm.trans c1.1))]; exact h3
  · rw [ite_eq_left (Classical.not_not.1 (of_decide_eq_false ((nv_not hex).symm.trans c1.1)))]; exact h3

/-- **A run of 32 positions.** -/
theorem p_run (hpl : Placed code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem (pregs J) [1, 2, 4]) (hI : PIn J s0.dmem) (hB : PBase J s0) (p : Nat) (hp : p < 50) (st : MachineState) (H : PRun J k s0 p st) : Eventually tr (PRun J k s0 (p + 1)) st := by
  refine eventually_trans _ _ _ _ (p_split hpl hl W hI hB hp H) fun s0' H0 ↦ ?_
  refine eventually_trans _ _ _ _ (loop (P := PWordPc J k s0 p) (n := 3) (fun w hw st h ↦ eventually_trans _ _ _ _ (p_zero hpl hl W hw h) fun _ h ↦
    eventually_trans _ _ _ _ (loop (fun T hT st h ↦ p_map hpl hl W hI hB hw T hT st h) h 32 (Nat.le_refl _)) fun _ h ↦ p_words hpl hl W hp hw h) H0 3 (Nat.le_refl _)) fun s1 ⟨H1, hpc1⟩ ↦ ?_
  have rxe : (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval (wenv s1.data [] [] 0) = BitVec.ofNat 64 (p + 1) := nv_add (show (Sym.reg .rax).eval _ = _ from H1.rax) (nv_lit 1)
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 50)).eval (wenv s1.data [] [] 0) = decide (p + 1 = 50) := nv_eq rxe (nv_lit 50) (by omega) (by decide)
  have post : ∀ {s : MachineState}, Match (wenv s1.data [] [] 0) wPe.S0 s.data → s.pc = Host.addrOf (k + if p + 1 = 50 then 4948 else 4682) → PRun J k s0 (p + 1) s := fun {s} g1 pc ↦ by
    obtain ⟨A2, -, -⟩ := H1.at_.quiet W winNil g1 p_quiet.2 p_keeps.2.2.2.2 (by intro r; cases r <;> decide)
    refine ⟨A2, pc, (g1.regs .rax _ pe_regs.1).trans rxe, (g1.regs .r13 _ pe_regs.2).trans ((ev_ad_lit _ H1.r13).trans ?_)⟩
    rw [add_off]; exact at_eq _ (by omega)
  refine Win.walk hl hpl wPe (ret := 0) (winNil (d := s1.data.dmem)) hpc1 (match_ofMachine_ro trivial trivial trivial trivial trivial) ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨g1, c1, g3⟩ ↦ .done _ (post g1 ?_), fun s ⟨g1, c1, g3⟩ ↦ .done _ (post g1 ?_), trivial⟩
  · rw [ite_eq_right (of_decide_eq_true ((nv_not hex).symm.trans c1.1))]; exact g3
  · rw [ite_eq_left (Classical.not_not.1 (of_decide_eq_false ((nv_not hex).symm.trans c1.1)))]; exact g3

/-- **A block's row**, from the loop's head to its end. -/
theorem pad_rows (hpl : Placed code k) (hl : Lift tr Rd Wr) {st : MachineState} (W : Win Rd Wr st.data.dmem (pregs J) [1, 2, 4]) (hI : PIn J st.data.dmem) (hB : PBase J st.data) (hpc : st.pc = Host.addrOf (k + 4682)) (hax : reg st.data .rax = 0)
    (h13 : reg st.data .r13 = J.src + 1984#64) : Eventually tr (fun s ↦ s.pc = Host.addrOf (k + 4948) ∧ PAt J st.data 150 s.data) st := by
  have H0 : PRun J k st.data 0 st := ⟨⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ _ _ _ _ h ↦ absurd h (by omega)⟩, hpc, hax, h13⟩
  exact (loop (fun p hp st H ↦ p_run hpl hl W hI hB p hp st H) H0 50 (Nat.le_refl _)).monoR fun s H ↦ ⟨H.pc, H.at_⟩

omit [Host] in
/-- **The row's words.** -/
theorem PAt.word {s0 m : MachineData} (hA : PAt J s0 150 m) {w : Nat} (hw : w < 4800) : WordAt m.dmem (J.D + BitVec.ofNat 64 (8 * w)) 8 (mapRowM J.mats J.blk 0 w) := by
  have hB : ∀ r, outByteM J.mats J.blk (w % 1600) 0 (8 * (w / 1600) + r) < 2 ^ 8 := fun r ↦ outByteM_lt _ _ _ _ _
  have e : mapRowM J.mats J.blk 0 w = (List.range 8).foldl (fun x r ↦ x ||| outByteM J.mats J.blk (w % 1600) 0 (8 * (w / 1600) + r) <<< (8 * r)) 0 := by
    show (if w < 3 * 1600 then _ else _) = _
    rw [ite_eq_left (by omega)]; rfl
  rw [e]
  refine wordAt_of_digits (ProverAsm.Model.KeccakGkr.Callees.foldl_or_bytes_lt _ hB 8) fun r hr ↦ ?_
  rw [add_off, show 8 * w + r = 12800 * (w / 1600) + 8 * (w % 1600) + r by omega, hA.out _ (by omega) _ (Nat.mod_lt _ (by decide)) r hr (by omega)]
  refine congrArg some (UInt8.toNat_inj.1 ?_)
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show (2 : ℕ) ^ 8 = 256 from rfl, digits_or hB 8 r hr]
  exact Nat.mod_eq_of_lt (hB r)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.pad_rows
