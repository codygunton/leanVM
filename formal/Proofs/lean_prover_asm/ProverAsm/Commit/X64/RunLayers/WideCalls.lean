module

public import ProverAsm.Commit.X64.RunLayers.WideMem
import ProverAsm.Heavy

/-!
# `run_layers`: a block of a sweep

`run_layers` calls one of its three leaves for each block of a sweep: `s0` for three layers, `s1` for two, `s2` for
one. The first sweep reads the source, if there is one. The open inputs are the leaves' contracts `OctIn`, `QuadIn` and
`LoneIn`.

- `WCx.Sweep`: the numbers of a block. `WCx.blockW`: the frame's words in the loop over a sweep's blocks.
- `WCx.LeafAt`: what a leaf's entry has. `Ok.leafAt` proves it, `Ok.leafRd` and `Ok.leafWr` give the leaf its bytes.
- `WCx.Call r`: the call of the leaf of a sweep of `r` layers does one block more. `oct_done`, `quad_done` and
  `lone_done` prove it.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (apart_of octL quadL loneL OctIn QuadIn LoneIn LeafRd leaf_tables)

set_option Elab.async false

@[expose] public section

namespace WCx

/-- A block's words in the sweep from layer `L`. -/
def wid (X : WCx) (L : Nat) : Nat := 2 ^ (X.a.N - L) * X.a.numNtts

/-- The words of a sweep of `r` layers from `L`: its blocks, a block's words, the record of the block's number, a slab's
rows. -/
def sweepW (X : WCx) (L r : Nat) : List (Nat × BitVec 64) :=
  [(168, BitVec.ofNat 64 (2 ^ (L - X.a.outer))), (48, BitVec.ofNat 64 (X.wid L)), (144, fw X.m0 256),
    (152, fw X.m0 168), (24, BitVec.ofNat 64 (2 ^ (X.a.N - L - r)))]

/-- The captures' words. -/
def capW (X : WCx) : Nat → List (Nat × BitVec 64)
  | 3 => [(56, reg X.m0 .rdi), (64, fw X.m0 16), (72, fw X.m0 144), (80, fw X.m0 48), (88, X.a.bufPtr),
      (96, BitVec.ofNat 64 X.a.buf.length), (104, fw X.m0 128), (112, fw X.m0 24), (120, fw X.m0 232)]
  | 2 => [(56, fw X.m0 144), (64, reg X.m0 .rdi), (72, fw X.m0 16), (80, fw X.m0 48), (88, X.a.bufPtr),
      (96, BitVec.ofNat 64 X.a.buf.length), (104, fw X.m0 128), (112, fw X.m0 24), (120, fw X.m0 232)]
  | _ => [(56, reg X.m0 .rdi), (64, fw X.m0 16), (72, fw X.m0 144), (80, fw X.m0 48), (88, fw X.m0 128),
      (96, X.a.bufPtr), (104, BitVec.ofNat 64 X.a.buf.length), (112, fw X.m0 24), (120, fw X.m0 232)]

/-- The words in the loop over a sweep's blocks. -/
def blockW (X : WCx) (L r : Nat) (o : Option (BitVec 64 × Nat)) : List (Nat × BitVec 64) :=
  X.sweepW L r ++ X.capW r ++ X.runW L o

/-- **The numbers of block `b` of a sweep** of `r` layers from `L`, a block that the sweep does. -/
structure Sweep (X : WCx) (r L b : Nat) : Prop where
  lo : X.a.first ≤ L
  hi : L < X.a.N
  rad : rad X.a L = r
  blk : b < 2 ^ (L - X.a.outer)
  live : Alive X.a L (b * 2 ^ (X.a.N - L))

/-- The region `r` is a part of the frame or of the arguments, off a callee's return address. -/
def Slot (X : WCx) (r : BitVec 64 × Nat) : Prop := ∃ o, r.1 = fw X.m0 o ∧ 8 ≤ o ∧ 0 < r.2 ∧ o + r.2 ≤ 280

/-- **What a leaf's entry has**, with `S` bytes of stack, for the block of `n` bytes at `p`. -/
structure LeafAt [Kraken.Labels] (X : WCx) (S : Nat) (m : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  align : (rspOf m).toNat % 16 = 8
  stack : StackOk m S
  tab : NttAt m.dmem (reg X.m0 .rdi) X.ev X.tb X.D
  ntt : ∀ r ∈ nttRegionsL (reg X.m0 .rdi) X.ev X.tb X.D, OffStackL m S r.1 r.2 ∧ Apart r.1 r.2 p n
  tabs : ∀ l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"], TablesAtL m S (twiddleTablesL ++ [(l, layersShuffleBytes)]) ∧
    TablesApart p n (twiddleTablesL ++ [(l, layersShuffleBytes)])
  got : GotAt m S [(p, n)] ["memcpy"]
  map : Mapped m.dmem p n
  off : OffStackL m S p n
  cell : ∀ r : BitVec 64 × Nat, X.Slot r → Mapped m.dmem r.1 r.2 ∧ OffStackL m S r.1 r.2 ∧ Apart r.1 r.2 p n

/-- The leaf of a sweep of `r` layers. -/
def leafW : Nat → Label
  | 3 => octL
  | 2 => quadL
  | _ => loneL

/-- **The call of the leaf of a sweep of `r` layers**: one block more is done. -/
def Call [Host] (X : WCx) (r : Nat) : Prop :=
  ∀ (L b : Nat) (o : Option (BitVec 64 × Nat)) (st : MachineState), X.Sweep r L b → (o = none ∨ o = X.src) →
    X.InW (X.blockW L r o) st.data → RowsAt X.D X.a (X.ip o) L b st.data.dmem →
    st.pc = Kraken.Labels.label! (leafW r) → rspOf st.data = fw X.m0 0 → reg st.data .rdi = fw X.m0 56 →
    reg st.data .rsi = BitVec.ofNat 64 b →
    X.Run (fun s => AtStop s ∨ s.pc = retOf st.data ∧ rspOf s.data = rspOf st.data + 8#64 ∧
      X.InW (X.blockW L r o) s.data ∧ RowsAt X.D X.a (X.ip o) L (b + 1) s.data.dmem ∧
      ∀ q, calleeSaved q = true → reg s.data q = reg st.data q) st

/-- The captures of a sweep of three layers at block `b`, as the leaf's contract reads them. -/
def octArgs (X : WCx) (L b : Nat) (o : Option (BitVec 64 × Nat)) : OctArgs where
  N := X.D
  self := reg X.m0 .rdi
  env := fw X.m0 56
  pLayer := fw X.m0 16
  pGlobal := fw X.m0 144
  pSub := fw X.m0 256
  pNb := fw X.m0 168
  pBe := fw X.m0 48
  pSrc := fw X.m0 128
  pE := fw X.m0 24
  pN := fw X.m0 232
  layer := L
  sub := X.a.sub
  nb := 2 ^ (L - X.a.outer)
  e := 2 ^ (X.a.N - L - 3)
  n := X.a.numNtts
  bufPtr := X.a.bufPtr
  bufLen := X.a.buf.length
  src := o
  b := b

/-- The captures of a sweep of two layers at block `b`, as the leaf's contract reads them. -/
def quadArgs (X : WCx) (L b : Nat) (o : Option (BitVec 64 × Nat)) : QuadArgs where
  N := X.D
  self := reg X.m0 .rdi
  env := fw X.m0 56
  pLayer := fw X.m0 16
  pGlobal := fw X.m0 144
  pSub := fw X.m0 256
  pNb := fw X.m0 168
  pBe := fw X.m0 48
  pSrc := fw X.m0 128
  pQ := fw X.m0 24
  pN := fw X.m0 232
  layer := L
  sub := X.a.sub
  nb := 2 ^ (L - X.a.outer)
  q := 2 ^ (X.a.N - L - 2)
  n := X.a.numNtts
  bufPtr := X.a.bufPtr
  bufLen := X.a.buf.length
  src := o
  b := b

/-- The captures of a sweep of one layer at block `b`, as the leaf's contract reads them. -/
def loneArgs (X : WCx) (L b : Nat) (o : Option (BitVec 64 × Nat)) : LoneArgs where
  N := X.D
  self := reg X.m0 .rdi
  env := fw X.m0 56
  pLayer := fw X.m0 16
  pGlobal := fw X.m0 144
  pSub := fw X.m0 256
  pNb := fw X.m0 168
  pBe := fw X.m0 48
  pSrc := fw X.m0 128
  pHalf := fw X.m0 24
  pN := fw X.m0 232
  layer := L
  sub := X.a.sub
  nb := 2 ^ (L - X.a.outer)
  half := 2 ^ (X.a.N - L - 1)
  n := X.a.numNtts
  bufPtr := X.a.bufPtr
  bufLen := X.a.buf.length
  src := o
  b := b

end WCx

end

public section

/-- The words of a list are data memory. -/
theorem ks_mapped {d : DataMem} {x : BitVec 64} {xs : List K} (h : KsAt d x xs) : Mapped d x (8 * xs.length) :=
  fun i hi => by
    rw [h.2 i (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]; exact hi)]
    rfl

namespace WCx

section
variable [Host] {X : WCx} {N S r L b : Nat} {o : Option (BitVec 64 × Nat)}

omit [Host] in
/-- A part of the frame, by its offset. -/
theorem slot_of (u k : Nat) (h : (Nat.ble 8 u && Nat.ble 1 k && Nat.ble (u + k) 280) = true) :
    X.Slot (fw X.m0 u, k) := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨u, rfl, h.1.1, h.1.2, h.2⟩

/-! ## The numbers -/

omit [Host] in
theorem Sweep.rle (F : X.Sweep r L b) : r ≤ X.a.N - L := by
  have h := radixLayers_le (X.a.N - L)
  have e : radixLayers (X.a.N - L) = r := F.rad
  omega

theorem Sweep.out (F : X.Sweep r L b) (C : X.Ok N) : X.a.outer ≤ L := Nat.le_trans C.pre.layers.1 F.lo

theorem Sweep.nums (F : X.Sweep r L b) (C : X.Ok N) : (X.a.sub < 2 ^ 64 ∧ 2 ^ (L - X.a.outer) < 2 ^ 64) ∧
    2 ^ (X.a.N - L) < 2 ^ 64 ∧ X.a.numNtts < 2 ^ 64 ∧ b < 2 ^ 64 ∧ 0 < X.wid L ∧
    b * X.wid L + X.wid L ≤ X.a.buf.length := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := C.pre.layers
  have hlo := F.lo
  have hhi := F.hi
  have p1 : 2 ^ X.a.outer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2 ^ (L - X.a.outer) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p3 : 2 ^ (X.a.N - L) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb := F.blk
  have hw : 0 < X.wid L := Nat.mul_pos (Nat.two_pow_pos _) C.pre.pos
  have hlen : b * X.wid L + X.wid L ≤ X.a.buf.length := by
    have h := Nat.mul_le_mul_right (X.wid L) (show b + 1 ≤ 2 ^ (L - X.a.outer) from hb)
    rw [Nat.add_mul, Nat.one_mul] at h
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    unfold wid
    rw [C.pre.len, rows_split (F.out C) (Nat.le_of_lt hhi), Nat.mul_assoc]
  have hn : X.a.numNtts ≤ X.wid L := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hlt := C.bufLt
  exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, hw, hlen⟩

/-! ## A leaf's entry -/

/-- **What a leaf's entry has.** -/
theorem Ok.leafAt (C : X.Ok N) {ws : List (Nat × BitVec 64)} {m : MachineData} (Q : X.InW ws m)
    (hS : S + 224 ≤ X.S) (hsp : rspOf m = fw X.m0 0) {u n : Nat} (hn : 0 < n) (hu : u + n ≤ 8 * X.a.buf.length) :
    X.LeafAt S m (X.a.bufPtr + BitVec.ofNat 64 u) n := by
  have hr := C.room'
  have P := C.pre
  have h1 := hr.low
  have h2 := hr.high
  have h3 := hr.frame
  have hnw := C.bufNw
  obtain ⟨e1, e2, e3⟩ := callee_low hr hS hsp
  have eb : (X.a.bufPtr + BitVec.ofNat 64 u).toNat = X.a.bufPtr.toNat + u :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  -- a region off the buffer is off the block
  have hap : ∀ {p : BitVec 64} {k : Nat}, Apart p k X.a.bufPtr (8 * X.a.buf.length) →
      Apart p k (X.a.bufPtr + BitVec.ofNat 64 u) n := fun {p k} h => by
    unfold Apart at h ⊢
    omega
  have hoff : ∀ {p : BitVec 64} {k : Nat}, OffStack X.m0 X.S p k → OffStackL m S p k := fun h =>
    ⟨h.1, callee_apart hr hS hsp h.2⟩
  have hsame : ∀ {p : BitVec 64} {k : Nat}, OffStack X.m0 X.S p k → Apart p k X.a.bufPtr (8 * X.a.buf.length) →
      ∀ q, InRange p k q → m.dmem.get? q = X.m0.dmem.get? q := fun h h' q hq => Q.same q (C.off_own h h' hq)
  refine ⟨?_, ⟨e2, by omega, fun i hi => ?_⟩, ?_, fun r hr' => ?_, fun l hl => ⟨fun t ht => ?_, fun t ht => ?_⟩,
    ⟨fun l hl => ?_, List.pairwise_singleton _ _⟩, fun i hi => ?_, ⟨?_, ?_⟩, fun r hr' => ?_⟩
  · have := P.align
    omega
  · -- the callee's stack is data memory
    have h4 := P.stack.2.2 (X.S - 224 - S + i) (by omega)
    have e : rspOf X.m0 - BitVec.ofNat 64 X.S + BitVec.ofNat 64 (X.S - 224 - S + i) =
        rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i := by
      have e4 := stk_toNat hr
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), e3, e4]
      omega
    rw [e] at h4
    exact Q.kept _ h4
  · refine ProverAsm.Commit.X64.Keep.nttAt_agree P.ntt (P.nttOff _ (List.mem_cons_self ..)).1.1 fun q ⟨r, hr', hq⟩ => ?_
    exact hsame (P.nttOff r hr').1 (P.nttOff r hr').2 q hq
  · exact ⟨hoff (P.nttOff r hr').1, hap (P.nttOff r hr').2⟩
  · obtain ⟨ht1, ht2⟩ := leaf_tables hl t ht
    obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := P.tables t ht1
    have ho : OffStack X.m0 X.S (Kraken.label! t.1).toBitVec t.2.length := ⟨b4, b5⟩
    exact ⟨fun i hi => (hsame ho (Or.symm (P.tablesOff t ht1)) _ (inRange_ofLt hi)).trans (b1 i hi),
      fun i hi => Q.kept _ (b3 i hi), hoff ho, ht2 ▸ b2⟩
  · exact hap (Or.symm (P.tablesOff t (leaf_tables hl t ht).1))
  · obtain rfl := List.mem_singleton.mp hl
    have hg : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat :=
      P.got.1.of_agree fun i hi => Q.same _ fun h => by
        have ho := P.gotOff _ (inRange_ofLt hi)
        exact h.elim ho.2 fun h => ho.1 (BarFix.toRet h)
    refine ⟨bytesAt_of_word hg, P.got.2, apart_of (by decide) (Nat.succ_pos _) fun q hq hq' =>
      (P.gotOff q hq).1 (BarFix.toRet (callee_ret hr hS hsp hq')), fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    exact apart_of (by decide) hn fun q hq hq' => (P.gotOff q hq).2 (in_part hu hq')
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Q.kept _ (ks_mapped P.buf _ (by omega))
  · unfold NoWrap
    omega
  · have h4 := C.bufOff
    unfold Apart
    omega
  · obtain ⟨p, k⟩ := r
    obtain ⟨v, hv, v1, v2, v3⟩ := hr'
    simp only at hv v2 v3
    subst hv
    have ev := fw_toNat hr (o := v) (by omega)
    have h4 := C.bufOff
    refine ⟨fun i hi => ?_, ⟨?_, ?_⟩, ?_⟩
    · show (m.dmem.get? (fw X.m0 v + BitVec.ofNat 64 i)).isSome
      rw [fw_add]
      exact C.frame_map Q.kept (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi v) v3)
    · show (fw X.m0 v).toNat + k ≤ 2 ^ 64
      omega
    · show Apart (fw X.m0 v) k _ _
      unfold Apart
      omega
    · show Apart (fw X.m0 v) k _ _
      unfold Apart
      omega

/-- **A leaf's source**, the block's part of the call's. -/
theorem Ok.leafSrc (C : X.Ok N) (ho : o = none ∨ o = X.src) {ws : List (Nat × BitVec 64)} {m : MachineData}
    (Q : X.InW ws m) (hS : S + 224 ≤ X.S) (hsp : rspOf m = fw X.m0 0) {u n : Nat} (hu : u + n ≤ 8 * X.a.buf.length)
    (hn : 0 < n) {p : BitVec 64} {len : Nat} (h : o = some (p, len)) :
    p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = X.a.buf.length ∧ Mapped m.dmem (p + BitVec.ofNat 64 u) n ∧
      OffStackL m S (p + BitVec.ofNat 64 u) n ∧ Apart (p + BitVec.ofNat 64 u) n (X.a.bufPtr + BitVec.ofNat 64 u) n := by
  obtain ⟨xs, -, h1, h2, h3, h4, h5, h6⟩ := C.srcOk ho h
  have hr := C.room'
  have hnw := C.bufNw
  have h7 := h5.1
  unfold NoWrap at h7
  have e1 : (p + BitVec.ofNat 64 u).toNat = p.toNat + u := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have e2 : (X.a.bufPtr + BitVec.ofNat 64 u).toNat = X.a.bufPtr.toNat + u :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨h2, h5.1, h3, fun i hi => ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Q.kept _ (ks_mapped h4 _ (by omega))
  · unfold NoWrap
    omega
  · have h8 := callee_apart hr hS hsp h5.2
    unfold Apart at h8 ⊢
    omega
  · unfold Apart at h6 ⊢
    omega

/-- **A leaf's reads are the call's.** -/
theorem Ok.leafRd (C : X.Ok N) (ho : o = none ∨ o = X.src) {m : MachineData} (hS : S + 224 ≤ X.S)
    (hsp : rspOf m = fw X.m0 0) {cs : List (BitVec 64 × Nat)} (hcs : ∀ r ∈ cs, X.Slot r) {u n : Nat}
    (hu : u + n ≤ 8 * X.a.buf.length) :
    ∀ q, LeafRd S (nttRegionsL (reg X.m0 .rdi) X.ev X.tb X.D ++ cs) (X.a.bufPtr + BitVec.ofNat 64 u, n)
      (o.map fun s => (s.1 + BitVec.ofNat 64 u, n)) m q → X.Rd q := fun q hq => by
  rcases hq with ⟨r, hr, hq⟩ | hq | hq | ⟨s, hs, hq⟩ | hq
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact C.rd q (.inl ⟨r, List.mem_append_left _ hr, hq⟩)
      · obtain ⟨p, k⟩ := r
        obtain ⟨v, hv, -, -, v3⟩ := hcs _ hr
        simp only at hv v3 hq
        subst hv
        have hlt : (q - fw X.m0 v).toNat < k := hq
        rw [← BarFix.at_off (fw X.m0 v) q, fw_add]
        exact C.frame_rd (by omega)
    · exact C.rd q (.inl ⟨r, List.mem_append_right _ hr, hq⟩)
  · exact C.rd q (.inr (.inr (.inl hq)))
  · exact C.rd q (.inr (.inr (.inr (.inl (in_part hu hq)))))
  · cases h : o with
    | none =>
      rw [h] at hs
      exact absurd hs (Option.not_mem_none s)
    | some s' =>
      obtain ⟨p, len⟩ := s'
      obtain ⟨xs, h1, h2, -, h3, -, h5, -⟩ := C.srcOk ho h
      rw [h] at hs
      have hs' : some (p + BitVec.ofNat 64 u, n) = some s := hs
      cases hs'
      refine C.rd q (.inr (.inl ⟨(p, xs), h1, ?_⟩))
      show InRange p (8 * xs.length) q
      have h7 := h5.1
      unfold NoWrap at h7
      exact in_part (by omega) hq
  · exact C.rd q (.inr (.inr (.inr (.inr (.inl (BarFix.toRet (callee_ret C.room' hS hsp hq)))))))

/-- **A leaf's writes are the call's.** -/
theorem Ok.leafWr (C : X.Ok N) {m : MachineData} (hS : S + 224 ≤ X.S) (hsp : rspOf m = fw X.m0 0) {u n : Nat}
    (hu : u + n ≤ 8 * X.a.buf.length) :
    ∀ q, InRange (X.a.bufPtr + BitVec.ofNat 64 u) n q ∨ scratchRet m S q → X.Wr q := fun q hq =>
  C.wr q (hq.elim (fun hq => .inl (in_part hu hq)) fun hq => .inr (callee_ret C.room' hS hsp hq))

omit [Host] in
/-- The words in the loop over a sweep's blocks are words of the frame. -/
theorem blockW_off (X : WCx) (L r : Nat) (o : Option (BitVec 64 × Nat)) :
    ((X.blockW L r o).map Prod.fst).all (offSlots []) = true := by
  match r, o with
  | 0, none => rfl
  | 1, none => rfl
  | 2, none => rfl
  | 3, none => rfl
  | _ + 4, none => rfl
  | 0, some _ => rfl
  | 1, some _ => rfl
  | 2, some _ => rfl
  | 3, some _ => rfl
  | _ + 4, some _ => rfl

omit [Host] in
/-- The source's length, as a leaf's contract reads it. -/
theorem src_cell {d : DataMem} (W : Cells X.m0 (X.blockW L r o) d) :
    ∀ c ∈ (o.map fun s => (fw X.m0 128 + 8#64, BitVec.ofNat 64 s.2)).toList, wordOf d c.1 8 = c.2.toNat := by
  cases o with
  | none => exact fun c hc => absurd hc List.not_mem_nil
  | some s =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    show wordOf d (fw X.m0 128 + BitVec.ofNat 64 8) 8 = _
    rw [fw_add]
    exact (W (136, BitVec.ofNat 64 s.2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))))).2

/-- **After a leaf's return**: the state, with one block more. -/
theorem Ok.finish (C : X.Ok N) (F : X.Sweep r L b) (ho : o = none ∨ o = X.src) {m m' : MachineData}
    (Q : X.InW (X.blockW L r o) m) (R : RowsAt X.D X.a (X.ip o) L b m.dmem) (hS : S + 224 ≤ X.S)
    (hsp : rspOf m = fw X.m0 0) {p : BitVec 64} {be : Nat} (hbe : be = X.wid L)
    (hp : p = X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L)))
    (hsame : SameOutside m.dmem m'.dmem (fun q => InRange p (8 * be) q ∨ scratch m S q)) (hsv : Saved m m')
    (hdf : m'.df = false)
    (hin : ∀ s < 2 ^ (X.a.N - L), ∀ l < X.a.numNtts,
      kAt m'.dmem (X.a.bufPtr + BitVec.ofNat 64 (8 * ((b * 2 ^ (X.a.N - L) + s) * X.a.numNtts + l))) =
        stageA X.D X.a (L + rad X.a L) (b * 2 ^ (X.a.N - L) + s) l) :
    X.InW (X.blockW L r o) m' ∧ RowsAt X.D X.a (X.ip o) L (b + 1) m'.dmem := by
  subst hbe hp
  have hr := C.room'
  have hnw := C.bufNw
  obtain ⟨-, -, -, -, -, n6⟩ := F.nums C
  have hu : 8 * (b * X.wid L) + 8 * X.wid L ≤ 8 * X.a.buf.length := by omega
  have eb : (X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L))).toNat = X.a.bufPtr.toNat + 8 * (b * X.wid L) :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by have := (F.nums C).2.2.2.2.1; omega)
  have hown : ∀ q, InRange (X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L))) (8 * X.wid L) q ∨ scratch m S q →
      X.Own q := fun q hq => hq.elim (fun hq => .inl (in_part hu hq)) fun hq =>
    .inr (callee_ret hr hS hsp (BarFix.toRet hq))
  have h4 := C.bufOff
  refine ⟨⟨hdf, fun q hq => hsv.2 q (Q.kept q hq), fun q hq => (hsame q fun h => hq (hown q h)).trans (Q.same q hq),
    Q.words.callee hr hS hsp (by unfold NoWrap; omega) (by omega) hsame (blockW_off X L r o)⟩, ?_⟩
  refine R.step (F.out C) (Nat.le_of_lt F.hi) F.blk (by rw [← C.pre.len]; exact hnw) (fun q hq hq' => ?_) ?_ hin
  · rw [← C.pre.len] at hq
    exact hsame q fun h => h.elim hq' fun h => C.buf_stk hq (callee_ret hr hS hsp (BarFix.toRet h))
  · rw [← C.pre.len]
    exact (C.ip_off ho).imp_right fun h q hq => hsame q fun h' => h q hq (hown q h')

/-! ## The three leaves -/

/-- **A block of a sweep of three layers**, from its leaf's contract. -/
theorem oct_done {N0 : Nat} (hL : OctIn N0) (C : X.Ok N) (hN : N0 + 224 ≤ N) : X.Call 3 := by
  intro L b o st F ho Q R hpc hsp hdi hsi
  have W := Q.words
  have hroom := C.room
  obtain ⟨S, eS⟩ : ∃ S, S = X.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 224 ≤ X.S := by omega
  obtain ⟨⟨n1, n2⟩, n3, n4, n5, n6, n7⟩ := F.nums C
  obtain ⟨-, -, l3, l4, l5⟩ := C.pre.layers
  have hout := F.out C
  have hhi := F.hi
  have hrle := F.rle
  have h2e : 2 ^ (X.a.N - L) = 8 * 2 ^ (X.a.N - L - 3) := (slabs hout hrle).2
  let a := X.octArgs L b o
  have hbe : a.be = X.wid L := by
    show 8 * 2 ^ (X.a.N - L - 3) * X.a.numNtts = 2 ^ (X.a.N - L) * X.a.numNtts
    rw [h2e]
  have hblk : a.blk = X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L)) := by
    show X.a.bufPtr + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hu : 8 * (b * a.be) + 8 * a.be ≤ 8 * X.a.buf.length := by
    rw [hbe]
    omega
  have hpos : 0 < 8 * a.be := by
    rw [hbe]
    omega
  have A : X.LeafAt S st.data a.blk (8 * a.be) := C.leafAt Q hS hsp hpos hu
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 6 (o := 56) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 7 (o := 56) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 8 (o := 56) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 9 (o := 56) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 56) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 11 (o := 56) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 12 (o := 56) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 56) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 14 (o := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 2 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 3 (o := 144) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 20 (o := 256) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 0 (o := 168) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 1 (o := 48) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 16 (o := 128) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 17 (o := 232) rfl,
    src_cell W⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, X.Slot r :=
    List.forall_mem_cons.mpr ⟨slot_of 56 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 16 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 256 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 168 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 48 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 128 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 24 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : OctPre S a st.data := by
    refine ⟨Q.df, A.align, A.stack, hdi, ?_, hcells, fun r hr => A.cell r (hregs r hr), ⟨X.ev, X.tb, A.tab, A.ntt⟩,
      (A.tabs ".LCPI635_0" (by simp)).1, (A.tabs ".LCPI635_0" (by simp)).2, A.got, l4, ?_, dom_lt hout l5 F.blk, n1,
      n2, ?_, n4, ?_, C.bufLt, A.map, A.off, ?_⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n5]
    · show L + 2 < X.D
      omega
    · show 2 ^ (X.a.N - L - 3) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.a.buf.length
      rw [hbe, Nat.add_mul, Nat.one_mul]
      exact n7
    · rcases o with _ | ⟨p, len⟩
      · exact trivial
      · exact C.leafSrc ho Q hS hsp hu hpos rfl
  subst eS
  have E := hL a X.ev X.tb X.rt X.Rd X.Wr st.data hP A.tab (C.leafRd ho hS hsp hregs hu) (C.leafWr hS hsp hu)
  have es : (⟨st.data, Kraken.label! octL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at E
  refine Eventually.monoR E fun s hs => ?_
  rcases hs with hs | ⟨p1, p2, P⟩
  · exact .inl hs
  · refine .inr ⟨p1, p2, ?_⟩
    refine and_assoc.mp ⟨C.finish F ho Q R hS hsp hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_, P.2.2.1.1⟩
    obtain ⟨k', r', hk', hr', rfl⟩ : ∃ k' r', k' < 8 ∧ r' < 2 ^ (X.a.N - L - 3) ∧
        s' = k' * 2 ^ (X.a.N - L - 3) + r' :=
      ⟨s' / 2 ^ (X.a.N - L - 3), s' % 2 ^ (X.a.N - L - 3), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rw [h2e] at hs'; exact hs'), Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod' _ _).symm⟩
    have hp := P.1 r' hr' l hl k' hk'
    have b1 : a.blk + BitVec.ofNat 64 (8 * ((k' * 2 ^ (X.a.N - L - 3) + r') * X.a.numNtts + l)) =
        X.a.bufPtr + BitVec.ofNat 64
          (8 * ((b * 2 ^ (X.a.N - L) + (k' * 2 ^ (X.a.N - L - 3) + r')) * X.a.numNtts + l)) := by
      rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold wid
      congr 2
      ring
    rw [← b1]
    unfold stageA rad
    rw [stage_next l3 C.pre.layers.1 F.lo hhi, oct_next l4 l3 hout l5 F.blk F.rad hk' hr']
    refine hp.trans ?_
    have e : ((List.range 8).map fun i => kAt st.data.dmem (a.inPtr + BitVec.ofNat 64
        (8 * (a.start + (i * 2 ^ (X.a.N - L - 3) + r') * X.a.numNtts + l)))) = (List.range 8).map fun i =>
          stage X.D X.a.N X.a.first X.a.outer X.a.sub (input X.a) L
            (b * 2 ^ (X.a.N - L) + (i * 2 ^ (X.a.N - L - 3) + r')) l :=
      List.map_congr_left fun i hi => by
        have hi' := List.mem_range.mp hi
        have hlt : i * 2 ^ (X.a.N - L - 3) + r' < 2 ^ (X.a.N - L) := by
          rw [h2e]
          exact mul_add_lt hi' hr'
        refine Eq.trans ?_ (R.input hout (Nat.le_of_lt hhi) F.blk F.live hlt hl)
        have a1 : 8 * (a.start + (i * 2 ^ (X.a.N - L - 3) + r') * X.a.numNtts + l) =
            8 * ((b * 2 ^ (X.a.N - L) + (i * 2 ^ (X.a.N - L - 3) + r')) * X.a.numNtts + l) := by
          show 8 * (b * a.be + (i * 2 ^ (X.a.N - L - 3) + r') * X.a.numNtts + l) = _
          rw [hbe]
          unfold wid
          ring
        rw [a1]
        rfl
    exact congrArg (fun xs => (runSchedule radix8Schedule a.tws xs).getD k' 0) e

/-- **A block of a sweep of two layers**, from its leaf's contract. -/
theorem quad_done {N0 : Nat} (hL : QuadIn N0) (C : X.Ok N) (hN : N0 + 224 ≤ N) : X.Call 2 := by
  intro L b o st F ho Q R hpc hsp hdi hsi
  have W := Q.words
  have hroom := C.room
  obtain ⟨S, eS⟩ : ∃ S, S = X.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 224 ≤ X.S := by omega
  obtain ⟨⟨n1, n2⟩, n3, n4, n5, n6, n7⟩ := F.nums C
  obtain ⟨-, -, l3, l4, l5⟩ := C.pre.layers
  have hout := F.out C
  have hhi := F.hi
  have hrle := F.rle
  have h2e : 2 ^ (X.a.N - L) = 4 * 2 ^ (X.a.N - L - 2) := (slabs hout hrle).2
  let a := X.quadArgs L b o
  have hbe : a.be = X.wid L := by
    show 4 * 2 ^ (X.a.N - L - 2) * X.a.numNtts = 2 ^ (X.a.N - L) * X.a.numNtts
    rw [h2e]
  have hblk : a.blk = X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L)) := by
    show X.a.bufPtr + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hu : 8 * (b * a.be) + 8 * a.be ≤ 8 * X.a.buf.length := by
    rw [hbe]
    omega
  have hpos : 0 < 8 * a.be := by
    rw [hbe]
    omega
  have A : X.LeafAt S st.data a.blk (8 * a.be) := C.leafAt Q hS hsp hpos hu
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 6 (o := 56) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 7 (o := 56) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 8 (o := 56) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 9 (o := 56) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 56) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 11 (o := 56) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 12 (o := 56) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 56) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 2 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 3 (o := 144) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 20 (o := 256) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 0 (o := 168) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 14 (o := 16) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 1 (o := 48) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 16 (o := 128) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 17 (o := 232) rfl,
    src_cell W⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, X.Slot r :=
    List.forall_mem_cons.mpr ⟨slot_of 56 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 256 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 168 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 16 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 48 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 128 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 24 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : QuadPre S a st.data := by
    refine ⟨Q.df, A.align, A.stack, hdi, ?_, hcells, fun r hr => A.cell r (hregs r hr), ⟨X.ev, X.tb, A.tab, A.ntt⟩,
      (A.tabs ".LCPI636_0" (by simp)).1, (A.tabs ".LCPI636_0" (by simp)).2, A.got, l4, ?_, dom_lt hout l5 F.blk, n1,
      n2, ?_, n4, ?_, C.bufLt, A.map, A.off, ?_⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n5]
    · show L + 1 < X.D
      omega
    · show 2 ^ (X.a.N - L - 2) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.a.buf.length
      rw [hbe, Nat.add_mul, Nat.one_mul]
      exact n7
    · rcases o with _ | ⟨p, len⟩
      · exact trivial
      · exact C.leafSrc ho Q hS hsp hu hpos rfl
  subst eS
  have E := hL a X.ev X.tb X.rt X.Rd X.Wr st.data hP A.tab (C.leafRd ho hS hsp hregs hu) (C.leafWr hS hsp hu)
  have es : (⟨st.data, Kraken.label! quadL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at E
  refine Eventually.monoR E fun s hs => ?_
  rcases hs with hs | ⟨p1, p2, P⟩
  · exact .inl hs
  · refine .inr ⟨p1, p2, ?_⟩
    refine and_assoc.mp ⟨C.finish F ho Q R hS hsp hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_, P.2.2.1.1⟩
    obtain ⟨k', r', hk', hr', rfl⟩ : ∃ k' r', k' < 4 ∧ r' < 2 ^ (X.a.N - L - 2) ∧
        s' = k' * 2 ^ (X.a.N - L - 2) + r' :=
      ⟨s' / 2 ^ (X.a.N - L - 2), s' % 2 ^ (X.a.N - L - 2), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rw [h2e] at hs'; exact hs'), Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod' _ _).symm⟩
    have hp := P.1 r' hr' l hl k' hk'
    have b1 : a.blk + BitVec.ofNat 64 (8 * ((k' * 2 ^ (X.a.N - L - 2) + r') * X.a.numNtts + l)) =
        X.a.bufPtr + BitVec.ofNat 64
          (8 * ((b * 2 ^ (X.a.N - L) + (k' * 2 ^ (X.a.N - L - 2) + r')) * X.a.numNtts + l)) := by
      rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold wid
      congr 2
      ring
    rw [← b1]
    unfold stageA rad
    rw [stage_next l3 C.pre.layers.1 F.lo hhi, quad_next l4 l3 hout l5 F.blk F.rad hk' hr']
    refine hp.trans ?_
    have e : ((List.range 4).map fun i => kAt st.data.dmem (a.inPtr + BitVec.ofNat 64
        (8 * (a.start + (i * 2 ^ (X.a.N - L - 2) + r') * X.a.numNtts + l)))) = (List.range 4).map fun i =>
          stage X.D X.a.N X.a.first X.a.outer X.a.sub (input X.a) L
            (b * 2 ^ (X.a.N - L) + (i * 2 ^ (X.a.N - L - 2) + r')) l :=
      List.map_congr_left fun i hi => by
        have hi' := List.mem_range.mp hi
        have hlt : i * 2 ^ (X.a.N - L - 2) + r' < 2 ^ (X.a.N - L) := by
          rw [h2e]
          exact mul_add_lt hi' hr'
        refine Eq.trans ?_ (R.input hout (Nat.le_of_lt hhi) F.blk F.live hlt hl)
        have a1 : 8 * (a.start + (i * 2 ^ (X.a.N - L - 2) + r') * X.a.numNtts + l) =
            8 * ((b * 2 ^ (X.a.N - L) + (i * 2 ^ (X.a.N - L - 2) + r')) * X.a.numNtts + l) := by
          show 8 * (b * a.be + (i * 2 ^ (X.a.N - L - 2) + r') * X.a.numNtts + l) = _
          rw [hbe]
          unfold wid
          ring
        rw [a1]
        rfl
    exact congrArg (fun xs => (runSchedule radix4Schedule a.tws xs).getD k' 0) e

/-- **A block of a sweep of one layer**, from its leaf's contract. -/
theorem lone_done {N0 : Nat} (hL : LoneIn N0) (C : X.Ok N) (hN : N0 + 224 ≤ N) : X.Call 1 := by
  intro L b o st F ho Q R hpc hsp hdi hsi
  have W := Q.words
  have hroom := C.room
  obtain ⟨S, eS⟩ : ∃ S, S = X.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 224 ≤ X.S := by omega
  obtain ⟨⟨n1, n2⟩, n3, n4, n5, n6, n7⟩ := F.nums C
  obtain ⟨-, -, l3, l4, l5⟩ := C.pre.layers
  have hout := F.out C
  have hhi := F.hi
  have hrle := F.rle
  have h2e : 2 ^ (X.a.N - L) = 2 * 2 ^ (X.a.N - L - 1) := (slabs hout hrle).2
  let a := X.loneArgs L b o
  have hbe : a.be = X.wid L := by
    show 2 * 2 ^ (X.a.N - L - 1) * X.a.numNtts = 2 ^ (X.a.N - L) * X.a.numNtts
    rw [h2e]
  have hblk : a.blk = X.a.bufPtr + BitVec.ofNat 64 (8 * (b * X.wid L)) := by
    show X.a.bufPtr + BitVec.ofNat 64 (8 * (b * a.be)) = _
    rw [hbe]
  have hu : 8 * (b * a.be) + 8 * a.be ≤ 8 * X.a.buf.length := by
    rw [hbe]
    omega
  have hpos : 0 < 8 * a.be := by
    rw [hbe]
    omega
  have A : X.LeafAt S st.data a.blk (8 * a.be) := C.leafAt Q hS hsp hpos hu
  have hcells : ∀ c ∈ a.cells, wordOf st.data.dmem c.1 8 = c.2.toNat :=
    List.forall_mem_cons.mpr ⟨cell_at W 5 (o := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 6 (o := 56) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 7 (o := 56) (j := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 8 (o := 56) (j := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 9 (o := 56) (j := 32) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 10 (o := 56) (j := 40) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 11 (o := 56) (j := 48) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 12 (o := 56) (j := 56) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 13 (o := 56) (j := 64) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 14 (o := 16) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 2 (o := 144) rfl,
    List.forall_mem_cons.mpr ⟨cell_add W 3 (o := 144) (j := 8) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 20 (o := 256) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 0 (o := 168) rfl,
    List.forall_mem_cons.mpr ⟨(cell_at W 1 (o := 48) rfl).trans
      (congrArg (fun n => (BitVec.ofNat 64 n).toNat) hbe.symm),
    List.forall_mem_cons.mpr ⟨cell_at W 16 (o := 128) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 4 (o := 24) rfl,
    List.forall_mem_cons.mpr ⟨cell_at W 17 (o := 232) rfl,
    src_cell W⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hregs : ∀ r ∈ a.cellRegions, X.Slot r :=
    List.forall_mem_cons.mpr ⟨slot_of 56 72 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 16 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 144 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 256 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 168 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 48 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 128 16 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 24 8 rfl,
    List.forall_mem_cons.mpr ⟨slot_of 232 8 rfl,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hP : LonePre S a st.data := by
    refine ⟨Q.df, A.align, A.stack, hdi, ?_, hcells, fun r hr => A.cell r (hregs r hr), ⟨X.ev, X.tb, A.tab, A.ntt⟩,
      (A.tabs ".LCPI637_0" (by simp)).1, (A.tabs ".LCPI637_0" (by simp)).2, A.got, l4, ?_, dom_lt hout l5 F.blk, n1,
      n2, ?_, n4, ?_, C.bufLt, A.map, A.off, ?_⟩
    · show (reg st.data .rsi).toNat = b
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n5]
    · show L < X.D
      omega
    · show 2 ^ (X.a.N - L - 1) < 2 ^ 64
      omega
    · show (b + 1) * a.be ≤ X.a.buf.length
      rw [hbe, Nat.add_mul, Nat.one_mul]
      exact n7
    · rcases o with _ | ⟨p, len⟩
      · exact trivial
      · obtain ⟨s1, -, s3⟩ := C.leafSrc ho Q hS hsp hu hpos rfl
        exact ⟨s1, s3⟩
  subst eS
  have E := hL a X.ev X.tb X.rt X.Rd X.Wr st.data hP A.tab (C.leafRd ho hS hsp hregs hu) (C.leafWr hS hsp hu)
  have es : (⟨st.data, Kraken.label! loneL⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at E
  refine Eventually.monoR E fun s hs => ?_
  rcases hs with hs | ⟨p1, p2, P⟩
  · exact .inl hs
  · refine .inr ⟨p1, p2, ?_⟩
    -- the block's two halves
    have hlo : ∀ r < 2 ^ (X.a.N - L - 1), ∀ l < X.a.numNtts,
        kAt s.data.dmem (X.a.bufPtr + BitVec.ofNat 64 (8 * ((b * 2 ^ (X.a.N - L) + r) * X.a.numNtts + l))) =
            stageA X.D X.a (L + rad X.a L) (b * 2 ^ (X.a.N - L) + r) l ∧
          kAt s.data.dmem (X.a.bufPtr + BitVec.ofNat 64
              (8 * ((b * 2 ^ (X.a.N - L) + (2 ^ (X.a.N - L - 1) + r)) * X.a.numNtts + l))) =
            stageA X.D X.a (L + rad X.a L) (b * 2 ^ (X.a.N - L) + (2 ^ (X.a.N - L - 1) + r)) l := fun r hr' l hl => by
      have hp := P.1 r hr' l hl
      have i1 := R.input hout (Nat.le_of_lt hhi) F.blk F.live (s := r) (by omega) hl
      have i2 := R.input hout (Nat.le_of_lt hhi) F.blk F.live (s := 2 ^ (X.a.N - L - 1) + r) (by omega) hl
      have a1 : 8 * (a.start + r * X.a.numNtts + l) = 8 * ((b * 2 ^ (X.a.N - L) + r) * X.a.numNtts + l) := by
        show 8 * (b * a.be + r * X.a.numNtts + l) = _
        rw [hbe]
        unfold wid
        ring
      have a2 : 8 * (a.start + (2 ^ (X.a.N - L - 1) + r) * X.a.numNtts + l) =
          8 * ((b * 2 ^ (X.a.N - L) + (2 ^ (X.a.N - L - 1) + r)) * X.a.numNtts + l) := by
        show 8 * (b * a.be + (2 ^ (X.a.N - L - 1) + r) * X.a.numNtts + l) = _
        rw [hbe]
        unfold wid
        ring
      have b1 : a.blk + BitVec.ofNat 64 (8 * (r * X.a.numNtts + l)) =
          X.a.bufPtr + BitVec.ofNat 64 (8 * ((b * 2 ^ (X.a.N - L) + r) * X.a.numNtts + l)) := by
        rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
        unfold wid
        congr 2
        ring
      have b2 : a.blk + BitVec.ofNat 64 (8 * ((2 ^ (X.a.N - L - 1) + r) * X.a.numNtts + l)) =
          X.a.bufPtr + BitVec.ofNat 64
            (8 * ((b * 2 ^ (X.a.N - L) + (2 ^ (X.a.N - L - 1) + r)) * X.a.numNtts + l)) := by
        rw [hblk, BitVec.add_assoc, ← BitVec.ofNat_add]
        unfold wid
        congr 2
        ring
      have o' := lone_next (f := stageA X.D X.a L) (l := l) l4 l3 hout l5 F.blk F.rad hr'
      rw [← a1] at i1
      rw [← a2] at i2
      rw [← i1, ← i2] at o'
      rw [← b1, ← b2]
      have en : stageA X.D X.a (L + rad X.a L) =
          sweep (AdditiveNtt.standard X.D) X.a.N X.a.outer X.a.sub L (stageA X.D X.a L) :=
        stage_next l3 C.pre.layers.1 F.lo hhi
      rw [en]
      exact ⟨hp.1.trans o'.1.symm, hp.2.trans o'.2.symm⟩
    refine and_assoc.mp ⟨C.finish F ho Q R hS hsp hbe hblk P.2.1 P.2.2.1 P.2.2.2 fun s' hs' l hl => ?_, P.2.2.1.1⟩
    by_cases h : s' < 2 ^ (X.a.N - L - 1)
    · exact (hlo s' h l hl).1
    · have h' := (hlo (s' - 2 ^ (X.a.N - L - 1)) (by omega) l hl).2
      rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at h'

end

end WCx

end

#guard_axioms WCx.oct_done
#guard_axioms WCx.quad_done
#guard_axioms WCx.lone_done

end ProverAsm.Commit.X64.RunLayers.Wide
