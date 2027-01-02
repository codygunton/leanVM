module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Ctx
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Spec
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: the calls and the divisions (x86-64)

- `Returned`: what every call inside a segment leaves. `memset_go`, `memcpy_go`, `add_go`: `memset`, `memcpy` and `Round::add`, called from the frame's base.
- `div_go`: one `div`, 32 or 64 bits wide, of numbers.
- `Cx.Go`, `go_run`, `go_call`, `go_end`: the claim's walk by segments.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off lim_at ldW ptr0)
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.FieldE (F192)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame FieldAt srcLabels srcWords AddSpecIn roundAddLabel)

@[expose] public section

/-- **After a call from the frame's base** at `st` that wrote only bytes `D` of the kind `κ` besides its stack. -/
structure Returned [Kraken.Labels] (x : Cx) (p : Option (BitVec 64)) (l : List (Nat × BitVec 64)) (κ : Kd) (D : BitVec 64 → Prop) (st s : MachineState) : Prop where
  pc : s.pc = retOf st.data
  rsp : rspOf s.data = x.B + 8#64
  regs : ∀ r, calleeSaved r = true → reg s.data r = reg st.data r
  df : s.data.df = false
  mem : Mem x p l s.data.dmem
  other : ∀ κ', κ' ≠ κ → ∀ q, x.In p κ' q → s.data.dmem.get? q = st.data.dmem.get? q
  rest : ∀ q, x.In p κ q → ¬ D q → s.data.dmem.get? q = st.data.dmem.get? q

/-- The claim's walk from `st`, with the blocks `bs` and `n` segment ends before its last. -/
def Cx.Go [Host] (x : Cx) (Mid : List (BitVec 64 × Nat) → DataMem → Prop) (End : List (BitVec 64 × Nat) → MachineState → Prop) (n : Nat) (bs : List (BitVec 64 × Nat))
    (st : MachineState) : Prop := AllocGo x.rt x.S x.tb x.RN x.WN x.m0 Mid x.stp End n bs st

end

public section

section
variable [Host] {x : Cx} {WInv : DataMem → Prop} {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} {l : List (Nat × BitVec 64)}

theorem Cx.Ok.lift (_hx : x.Ok WInv) : ∀ s P, step1Acc (x.rd bs) (x.wr bs) Host.exe s P → x.tr bs s P := fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-! ## `memset` and `memcpy` -/

/-- What the calls' memory facts need: the stack below the frame's base, and an empty one. -/
theorem Cx.Ok.stacks (hx : x.Ok WInv) {m : MachineData} (h : Mem x p l m.dmem) (hrsp : rspOf m = x.B) : StackOk m x.S' ∧ StackOk m 0 ∧
    ∀ q, scratchRet m x.S' q → x.rd bs q ∧ x.wr bs q := by
  refine ⟨hx.stackOk hrsp (by omega) h.low, hx.stackOk hrsp (by omega) h.low, fun q hq ↦ ?_⟩
  have := (hx.low hrsp (by omega) hq).1
  exact ⟨.inr (.inr (.inl this)), .inr (.inl this)⟩

/-- A region of a written kind other than the locals is apart from the return address that a call pushes. -/
theorem Cx.Ok.ret_apart (hx : x.Ok WInv) (hb : BufO x bs p) {r : Kd × BitVec 64 × Nat} (h : Rg x p r) (hne : r.1 ≠ .loc) : Apart r.2.1 r.2.2 x.B 8 := by
  have h1 : Apart r.2.1 r.2.2 x.B x.F := hx.apart hb h hx.locR hne
  have := hx.f8
  unfold Apart at h1 ⊢
  omega

/-- **`memset(a, 0, n)`.** -/
theorem memset_go (hx : x.Ok WInv) (hb : BufO x bs p) {st : MachineState} (hpc : st.pc = Kraken.label! "memset") (hrsp : rspOf st.data = x.B) (hdf : st.data.df = false)
    (h : Mem x p l st.data.dmem) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) {κ : Kd} (hκ : κ = .slot ∨ κ = .buf ∨ κ = .tab) {a : BitVec 64} {n : Nat} (hR : Rg x p (κ, a, n))
    (hrdi : reg st.data .rdi = a) (hrsi : reg st.data .rsi = 0) (hrdx : (reg st.data .rdx).toNat = n) :
    Eventually (x.tr bs) (fun s ↦ Returned x p l κ (InRange a n) st s ∧ ∀ i < n, s.data.dmem.get? (a + BitVec.ofNat 64 i) = some 0) st := by
  obtain ⟨s1, s2, s3⟩ := hx.stacks (bs := bs) h hrsp
  have hwr : ∀ q, InRange a n q → x.wr bs q := fun q hq ↦ (hx.rd_wr hb (hR.in hq)).2 (by rcases hκ with h | h | h <;> (show κ ≠ .fix; rw [h]; decide))
  subst hrdi hrdx
  have R := X64.memsetR_claim (Rd := x.rd bs) (Wr := x.wr bs) hx.budget st.data ⟨⟨s2, fun i hi ↦ h.map _ _ (hR.2.2 i hi), hR.2.1,
    by rw [hrsp]; exact hx.ret_apart hb hR (by rcases hκ with h | h | h <;> (show κ ≠ .loc; rw [h]; decide))⟩, s1, hx.rule hrsp hdf, fun q hq ↦ (s3 q hq).1,
    fun q hq ↦ hq.elim (hwr q) fun hq ↦ (s3 q hq).2⟩
  rw [← hpc] at R
  refine Eventually.monoR R fun s ⟨h1, h2, ⟨⟨d, ⟨_, hby, hs, hsv⟩, hd⟩, hk⟩, h3⟩ ↦ ?_
  have so : SameOutside st.data.dmem s.data.dmem fun q ↦ InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data x.S' q := fun q hq ↦
    (hd q fun h ↦ hq (.inr h)).trans (hs q fun h ↦ hq (.inl h))
  obtain ⟨m1, m2⟩ := h.call hx hb hrsp (n := x.S') (by omega) hk hκ (fun q hq ↦ hR.in hq) so hl
  refine ⟨⟨h1, by rw [h2, hrsp], hsv.1, h3, m1, m2, fun q hq hn ↦ so q fun h ↦ h.elim hn (hx.kd_low hb hrsp (by omega) hq)⟩, fun i hi ↦ ?_⟩
  rw [hd _ (hx.kd_low hb hrsp (by omega) (hR.2.2 i hi))]
  have := hby i (by simpa using hi)
  rw [this, List.getElem_replicate, show reg st.data .rsi = 0 from hrsi]
  rfl

/-- **`memcpy(a, s, n)`**, from a region of one kind to one of another; `n` may be zero. -/
theorem memcpy_go (hx : x.Ok WInv) (hb : BufO x bs p) {st : MachineState} (hpc : st.pc = Kraken.label! "memcpy") (hrsp : rspOf st.data = x.B) (hdf : st.data.df = false)
    (h : Mem x p l st.data.dmem) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) {κ κs : Kd} (hκ : κ = .slot ∨ κ = .buf ∨ κ = .tab) (hne : κs ≠ κ) {a s : BitVec 64} {n N N' : Nat}
    (hR : Rg x p (κ, a, N)) (hS : Rg x p (κs, s, N')) (h1 : n ≤ N) (h2 : n ≤ N') (hrdi : reg st.data .rdi = a) (hrsi : reg st.data .rsi = s)
    (hrdx : (reg st.data .rdx).toNat = n) :
    Eventually (x.tr bs) (fun s' ↦ Returned x p l κ (InRange a n) st s' ∧
      ∀ i < n, s'.data.dmem.get? (a + BitVec.ofNat 64 i) = st.data.dmem.get? (s + BitVec.ofNat 64 i)) st := by
  obtain ⟨s1, s2, s3⟩ := hx.stacks (bs := bs) h hrsp
  have nf : κ ≠ .fix ∧ κ ≠ .loc := by rcases hκ with h | h | h <;> (rw [h]; decide)
  have a1 : a.toNat + N ≤ 2 ^ 64 := hR.2.1
  have a2 : s.toNat + N' ≤ 2 ^ 64 := hS.2.1
  have sub : ∀ {b : BitVec 64} {m : Nat}, n ≤ m → b.toNat + m ≤ 2 ^ 64 → ∀ q, InRange b n q → InRange b m q := fun hm hw q hq ↦ Nat.lt_of_lt_of_le hq hm
  have hwr : ∀ q, InRange a n q → x.wr bs q := fun q hq ↦ (hx.rd_wr hb (hR.in (sub h1 a1 q hq))).2 nf.1
  have ap := hx.apart hb hR hS (Ne.symm hne)
  have ar := hx.ret_apart hb hR nf.2
  unfold Apart at ap ar
  have ap : a.toNat + N ≤ s.toNat ∨ s.toNat + N' ≤ a.toNat := ap
  have ar : a.toNat + N ≤ x.B.toNat ∨ x.B.toNat + 8 ≤ a.toNat := ar
  have hpre : MemcpyPre st.data := by
    refine ⟨s2, ?_⟩
    rw [hrdi, hrsi, hrdx, hrsp]
    exact ⟨fun i hi ↦ h.map _ _ (hR.2.2 i (Nat.lt_of_lt_of_le hi h1)), fun i hi ↦ h.map _ _ (hS.2.2 i (Nat.lt_of_lt_of_le hi h2)), by unfold NoWrap; omega,
      by unfold NoWrap; omega, by unfold Apart; omega, by unfold Apart; omega⟩
  have R := X64.memcpyR_claim (Rd := x.rd bs) (Wr := x.wr bs) hx.budget st.data ⟨hpre, s1, hx.rule hrsp hdf, fun q hq ↦ by
      rw [hrsi, hrdx] at hq
      exact hq.elim (fun hq ↦ (hx.rd_wr hb (hS.in (sub h2 a2 q hq))).1) fun hq ↦ (s3 q hq).1, fun q hq ↦ by
      rw [hrdi, hrdx] at hq
      exact hq.elim (hwr q) fun hq ↦ (s3 q hq).2⟩
  rw [← hpc] at R
  refine Eventually.monoR R fun s' ⟨r1, r2, ⟨⟨d, ⟨_, hby, hs, hsv⟩, hd⟩, hk⟩, r3⟩ ↦ ?_
  · rw [hrdi, hrsi, hrdx] at hby
    rw [hrdi, hrdx] at hs
    have so : SameOutside st.data.dmem s'.data.dmem fun q ↦ InRange a n q ∨ scratch st.data x.S' q := fun q hq ↦
      (hd q fun h ↦ hq (.inr h)).trans (hs q fun h ↦ hq (.inl h))
    obtain ⟨m1, m2⟩ := h.call hx hb hrsp (n := x.S') (by omega) hk hκ (fun q hq ↦ hR.in (sub h1 a1 q hq)) so hl
    refine ⟨⟨r1, by rw [r2, hrsp], hsv.1, r3, m1, m2, fun q hq hn ↦ so q fun h ↦ h.elim hn (hx.kd_low hb hrsp (by omega) hq)⟩, fun i hi ↦ ?_⟩
    rw [hd _ (hx.kd_low hb hrsp (by omega) (hR.2.2 i (Nat.lt_of_lt_of_le hi h1)))]
    have := hby i (by simpa [NativeRustcX64.bytesOf] using hi)
    have hm : (st.data.dmem.get? (s + BitVec.ofNat 64 i)).isSome := h.map _ _ (hS.2.2 i (Nat.lt_of_lt_of_le hi h2))
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hm
    rw [hb']
    refine this.trans ?_
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hb', Option.getD_some]

/-! ## `Round::add` -/

omit [Host] in
/-- A GOT slot as the functions' contracts read it. -/
theorem got_bytes [Kraken.Labels] {d : DataMem} {g : Label} (h : WordAt d (gotAddr g) 8 (Kraken.label! g).toBitVec.toNat) :
    BytesAt d (gotAddr g) (Int.toBytes 8 (Kraken.Labels.label! g).toBitVec.toInt) := fun i hi ↦ by
  simp only [Int.toBytes_length] at hi
  have hv := Sym.toBytes_setWidth (Kraken.Labels.label! g).toBitVec 8 i hi
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi), Option.some.injEq] at hv
  rw [h.get? hi, hv, Sym.byteOf, Nat.pow_mul]

omit [Host] in
/-- **The `Round` in memory that agrees on its bytes.** -/
theorem RoundAt.agree [Kraken.Labels] {d d' : DataMem} {R : RoundPtrs} {M : PassModel} (h : RoundAt d R M) (hd : ∀ r ∈ R.reads, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) =
    d.get? (r.1 + BitVec.ofNat 64 i)) : RoundAt d' R M := by
  have mem : ∀ r ∈ [(R.rd, 80), (R.wp, 8 * 9 * RoundAdd.width), (R.cp, 8 * 3 * RoundAdd.width), (R.fp, 96), (R.tbp, 8 * 3 * 256 * 24)], r ∈ R.reads := fun r hr ↦
    List.mem_append_right _ hr
  have u : ∀ {a : BitVec 64} {n o v : Nat}, (a, n) ∈ R.reads → o + 8 ≤ n → ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 o) v →
      ProverAsm.Statement.Commit.UsizeAt d' (a + BitVec.ofNat 64 o) v := fun hr ho h ↦ ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi ↦ by
    rw [add_off]; exact hd _ hr _ (by show _ + i < _; omega)
  have w : ∀ {a : BitVec 64} {n o v : Nat}, (a, n) ∈ R.reads → o + 8 ≤ n → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
    fun hr ho h ↦ h.of_agree fun i hi ↦ by rw [add_off]; exact hd _ hr _ (by show _ + i < _; omega)
  have ws : ∀ {a : BitVec 64} {n o m : Nat} {f : ℕ → ℕ}, (a, n) ∈ R.reads → o + 8 * m ≤ n → RoundAdd.WordsAt d (a + BitVec.ofNat 64 o) m f →
      RoundAdd.WordsAt d' (a + BitVec.ofNat 64 o) m f := fun hr ho h ↦ ⟨h.1, fun j hj ↦ by
    have := h.2 j hj
    rw [add_off] at this ⊢
    exact w hr (by omega) this⟩
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have ws0 : ∀ {a : BitVec 64} {n m : Nat} {f : ℕ → ℕ}, (a, n) ∈ R.reads → 8 * m ≤ n → RoundAdd.WordsAt d a m f → RoundAdd.WordsAt d' a m f := fun {a n m f} hr ho h ↦ by
    have := ws (o := 0) hr (by omega : 0 + 8 * m ≤ n) (by rw [z]; exact h)
    rwa [z] at this
  have rd := mem (R.rd, 80) (by simp)
  have fp := mem (R.fp, 96) (by simp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨g1, g2, g3, g4, g5, g6⟩, h9⟩ := h
  refine ⟨u rd (o := 32) (by decide) h1, u rd (o := 40) (by decide) h2, u rd (o := 56) (by decide) h3, u rd (o := 64) (by decide) h4, u rd (o := 72) (by decide) h5,
    ws0 (mem (R.wp, 8 * 9 * RoundAdd.width) (by simp)) (by decide) h6, ws0 (mem (R.cp, 8 * 3 * RoundAdd.width) (by simp)) (by decide) h7,
    ⟨u fp (o := 8) (by decide) g1, u fp (o := 16) (by decide) g2, ws fp (o := 48) (by decide) g3, w fp (o := 88) (by decide) g4, ws0 (mem (R.tbp, 8 * 3 * 256 * 24) (by simp)) (by decide) g5, g6⟩,
    fun i hi ↦ ⟨(h9 i hi).1, ws0 (n := 32) (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) (by decide) (h9 i hi).2⟩⟩

/-- The `Round`'s regions are among the bytes that the job reads. -/
theorem reads_rd {r : BitVec 64 × Nat} (hr : r ∈ x.R.reads) {q : BitVec 64} (hq : InRange r.1 r.2 q) : PassRd x.E x.R x.WRd q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, hq⟩))))))))))))))

/-- **A call of `Round::add`** on the worker's sums, with the rows' slices at `o` of the locals and the weight at `oe`; row `i` is `4800` words at `tp i`, in the buffer or
among the bytes that the claim only reads. -/
theorem add_go (hx : x.Ok WInv) (hb : BufO x bs p) (hadd : AddSpecIn x.S') {st : MachineState} (hpc : st.pc = Kraken.label! roundAddLabel) (hrsp : rspOf st.data = x.B)
    (hdf : st.data.df = false) (h : Mem x p l st.data.dmem) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) {o oe : Nat} (ho : 8 ≤ o ∧ o + 64 ≤ x.F) (hoe : 8 ≤ oe ∧ oe + 24 ≤ x.F)
    {tp : Fin 4 → BitVec 64} {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192} (hrdi : reg st.data .rdi = x.R.rd) (hrsi : reg st.data .rsi = sumsAddr x.L x.c.worker)
    (hrdx : reg st.data .rdx = x.B + BitVec.ofNat 64 o) (hrcx : reg st.data .rcx = x.B + BitVec.ofNat 64 oe)
    (hrows : ∀ i : Fin 4, WordAt st.data.dmem (x.B + BitVec.ofNat 64 (o + 16 * i.val)) 8 (tp i).toNat ∧ WordAt st.data.dmem (x.B + BitVec.ofNat 64 (o + 16 * i.val + 8)) 8 4800 ∧
      (∃ κ, (κ = .fix ∨ κ = .buf) ∧ Rg x p (κ, tp i, 38400)) ∧ ∀ j < 4800, WordAt st.data.dmem (tp i + BitVec.ofNat 64 (8 * j)) 8 (t i j))
    (heq : F192At st.data.dmem (x.B + BitVec.ofNat 64 oe) eq)
    (hsums : ∀ n < 72, WordAt st.data.dmem (sumsAddr x.L x.c.worker + BitVec.ofNat 64 (8 * n)) 8 (sums ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) :
    Eventually (x.tr bs) (fun s ↦ Returned x p l .slot (InRange (sumsAddr x.L x.c.worker) 576) st s ∧
      ∀ n < 72, WordAt s.data.dmem (sumsAddr x.L x.c.worker + BitVec.ofNat 64 (8 * n)) 8
        (RoundAdd.addQuadWords x.M.F x.M.tb x.M.a x.M.c t sums eq ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) st := by
  have hr := hx.rows
  have loc := hx.locR (p := p)
  have sR : Rg x p (.slot, sumsAddr x.L x.c.worker, 576) := hx.slotR.sub (o := x.L.rowsOff + 24) (by decide) (by omega)
  have rR : Rg x p (.loc, x.B + BitVec.ofNat 64 o, 64) := loc.sub (by decide) ho.2
  have eR : Rg x p (.loc, x.B + BitVec.ofNat 64 oe, 24) := loc.sub (by decide) hoe.2
  let A : RoundAdd.Args := ⟨x.R.rd, x.R.wp, x.R.cp, x.R.fp, x.R.tbp, sumsAddr x.L x.c.worker, x.B + BitVec.ofNat 64 o, tp, x.B + BitVec.ofNat 64 oe⟩
  -- the regions that the function reads, each of one kind that is not the slot
  have rdP : ∀ r ∈ x.R.reads, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; exact Nat.succ_pos _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  have rdK : ∀ r ∈ x.R.reads, Rg x p (.fix, r.1, r.2) := fun r hr ↦ by
    have hw : NoWrap r.1 r.2 := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr
    exact rdR (rdP r hr) hw fun i hi ↦ reads_rd hr (LibcWitness.inRange_ofNat hi (by unfold NoWrap at hw; omega))
  have hi8 : ∀ {o n : Nat}, 8 ≤ o ∧ o + n ≤ x.F → x.B.toNat + 8 ≤ (x.B + BitVec.ofNat 64 o).toNat := fun h ↦ by
    have := hx.loc_nw
    unfold NoWrap at this
    have := (rspOf x.m0).isLt
    have := hx.bHi
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have kinds : ∀ r ∈ A.reads, ∃ κ, κ ≠ .slot ∧ (κ = .loc → x.B.toNat + 8 ≤ r.1.toNat) ∧ Rg x p (κ, r.1, r.2) := fun r hr ↦ by
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨.fix, by decide, nofun, rdK r (List.mem_append_left _ hr)⟩
    · have q : ∀ r' ∈ [(x.R.rd, 80), (x.R.wp, 8 * 9 * RoundAdd.width), (x.R.cp, 8 * 3 * RoundAdd.width), (x.R.fp, 96), (x.R.tbp, 8 * 3 * 256 * 24)],
          ∃ κ, κ ≠ Kd.slot ∧ (κ = .loc → x.B.toNat + 8 ≤ r'.1.toNat) ∧ Rg x p (κ, r'.1, r'.2) := fun r' h' ↦ ⟨.fix, by decide, nofun, rdK r' (List.mem_append_right _ h')⟩
      have tr : ∀ i : Fin 4, ∃ κ, κ ≠ Kd.slot ∧ (κ = .loc → x.B.toNat + 8 ≤ (tp i).toNat) ∧ Rg x p (κ, tp i, 8 * 3 * RoundAdd.width) := fun i ↦ by
        obtain ⟨κ, hκ, R⟩ := (hrows i).2.2.1
        exact ⟨κ, by rcases hκ with rfl | rfl <;> decide, fun h ↦ absurd h (by rcases hκ with rfl | rfl <;> decide), R⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact q (x.R.rd, 80) (by simp)
      · exact q (x.R.wp, 8 * 9 * RoundAdd.width) (by simp)
      · exact q (x.R.cp, 8 * 3 * RoundAdd.width) (by simp)
      · exact q (x.R.fp, 96) (by simp)
      · exact q (x.R.tbp, 8 * 3 * 256 * 24) (by simp)
      · exact ⟨.loc, by decide, fun _ ↦ hi8 ho, rR⟩
      · exact tr 0
      · exact tr 1
      · exact tr 2
      · exact tr 3
      · exact ⟨.loc, by decide, fun _ ↦ hi8 hoe, eR⟩
  have hR : RoundAt st.data.dmem x.R x.M := RoundAt.agree hx.inp.round fun r hr i hi ↦ by
    have hw : NoWrap r.1 r.2 := (rdK r hr).2.1
    exact (h.fix _ ((rdK r hr).2.2 i hi)).trans (hx.same _ (.inl (reads_rd hr (LibcWitness.inRange_ofNat hi (by unfold NoWrap at hw; omega)))))
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hR
  have us := fun {a n} ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt (d := st.data.dmem) (a := a) (n := n)
  have stk : ∀ q, scratchRet st.data (x.S' + addFrame) q → scratchRet x.m0 x.S q ∧ q.toNat < x.B.toNat + 8 := fun q hq ↦ by
    obtain ⟨h1, h2, -⟩ := hx.low hrsp (by show x.S' + 4816 ≤ _; omega) hq
    exact ⟨h1, h2⟩
  have f8 := hx.f8
  obtain ⟨-, -, -, n4, n5⟩ := hx.nums
  have rs := (rspOf x.m0).isLt
  have lo : (rspOf st.data - BitVec.ofNat 64 (x.S' + addFrame)).toNat = x.B.toNat - (x.S' + 4816) := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; show (2 ^ 64 - (x.S' + 4816) % 2 ^ 64 + x.B.toNat) % 2 ^ 64 = _; omega
  have nS : NoWrap (rspOf st.data - BitVec.ofNat 64 (x.S' + addFrame)) (x.S' + addFrame + 8) := by
    unfold NoWrap; rw [lo]; show _ + (x.S' + 4816 + 8) ≤ _; omega
  have offS : ∀ {κ : Kd} {a : BitVec 64} {n : Nat}, Rg x p (κ, a, n) → (κ = .loc → x.B.toNat + 8 ≤ a.toNat) →
      Apart a n (rspOf st.data - BitVec.ofNat 64 (x.S' + addFrame)) (x.S' + addFrame + 8) := fun {κ a n} R hloc ↦ by
    by_cases hκ : κ = .loc
    · have := hloc hκ
      unfold Apart
      rw [lo]
      show _ ∨ _ + (x.S' + 4816 + 8) ≤ _
      omega
    · refine apart_of_off R.1 (Nat.succ_pos _) (fun i hi hq ↦ ?_) nS
      have K : x.In p κ (a + BitVec.ofNat 64 i) := R.2.2 i hi
      generalize a + BitVec.ofNat 64 i = q at hq K
      have q3 : _ ∧ _ < _ + (x.S' + 4816 + 8) := (Sym.inRange_iff nS).1 hq
      rw [lo] at q3
      have n1 : NoWrap (rspOf st.data - BitVec.ofNat 64 (x.S' + 4816)) (x.S' + 4816) := by
        show (rspOf st.data - BitVec.ofNat 64 (x.S' + addFrame)).toNat + _ ≤ _
        rw [lo]; omega
      by_cases hs : scratch st.data (x.S' + 4816) q
      · exact hx.kd_low hb hrsp (by omega) K hs
      · unfold scratch at hs
        rw [Sym.inRange_iff n1, show (rspOf st.data - BitVec.ofNat 64 (x.S' + 4816)).toNat = _ from lo] at hs
        exact hκ (hx.one hb K (show x.In p .loc _ from (Sym.inRange_iff hx.loc_nw).2 (by omega)))
  have mS : "memset" ∈ runtimeSyms := by decide
  have gR := hx.gotR (p := p) mS (by decide)
  have hpre : RoundAdd.AddPre x.S' A x.M.F x.M.tb x.M.a x.M.c t sums eq st.data := by
    refine ⟨hx.stackOk hrsp (by show x.S' + 4816 ≤ _; omega) h.low, hdf, by rw [hrsp]; exact hx.bAl, ⟨fun g hg ↦ ?_, List.pairwise_singleton _ _⟩, hrdi, hrsi, hrdx, hrcx,
      r1, r2, r3, r4, r5, r6, r7, r8, fun i ↦ ?_, heq, r9, ⟨sR.2.1, hsums⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hg
      exact ⟨got_bytes (h.got hx mS (by decide)), gR.2.1, offS gR nofun, fun _ h ↦ absurd h List.not_mem_nil⟩
    · obtain ⟨t1, t2, ⟨κ, -, tR⟩, t3⟩ := hrows i
      refine ⟨?_, ?_, tR.2.1, t3⟩
      · show ProverAsm.Statement.Commit.UsizeAt _ (x.B + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * i.val)) _
        rw [add_off]; exact us t1 (tp i).isLt
      · show ProverAsm.Statement.Commit.UsizeAt _ (x.B + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * i.val + 8)) _
        rw [add_off]; exact us t2 (by decide)
    · obtain ⟨κ, k1, -, kR⟩ := kinds r hr
      exact ⟨hx.apart hb sR kR (Ne.symm k1), kR.2.1, fun i hi ↦ h.map _ _ (kR.2.2 i hi)⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact offS sR nofun
      · obtain ⟨κ, -, k2, kR⟩ := kinds r hr
        exact offS kR k2
  have R := hadd (x.tr bs) (x.rd bs) (x.wr bs) hx.lift (fun m hm ↦ X64.memsetR_claim hx.budget m ⟨hm.1.1, hm.1.2.1, hm.1.2.2, fun q hq ↦ (hm.2.1 q hq).1,
    fun q hq ↦ hq.elim (hm.2.2 q) fun h ↦ (hm.2.1 q h).2⟩) A x.M.F x.M.tb x.M.a x.M.c t sums eq st.data ⟨hpre, fun r hr q hq ↦ ?_, fun q hq ↦ (hx.rd_wr hb (sR.in hq)).2 (show Kd.slot ≠ .fix by decide),
      fun q hq ↦ ⟨.inr (.inr (.inl (stk q hq).1)), .inr (.inl (stk q hq).1)⟩, fun q hq ↦ (hx.rd_wr hb (gR.in hq)).1⟩
  · rw [← hpc] at R
    refine Eventually.monoR R fun s ⟨r1, r2, ⟨q1, q2, q3, q4⟩⟩ ↦ ?_
    obtain ⟨m1, m2⟩ := h.call hx hb hrsp (n := x.S' + 4816) (by omega) q3.2 (.inl rfl) (fun q hq ↦ sR.in hq) q2 hl
    exact ⟨⟨r1, by rw [r2, hrsp], q3.1, q4, m1, m2, fun q hq hn ↦ q2 q fun h ↦ h.elim hn (hx.kd_low hb hrsp (n := x.S' + 4816) (by omega) hq)⟩, q1.2⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact (hx.rd_wr hb (sR.in hq)).1
    · obtain ⟨κ, -, -, kR⟩ := kinds r hr
      exact (hx.rd_wr hb (kR.in hq)).1

/-! ## The divisions -/

/-- **A division** `RDX:RAX / RCX` with RDX zero, of `a` by `b`, 64 bits wide, or 32 bits wide when both fit. -/
theorem div_go {code : List Directive} {k : Nat} (hp : Placed code k) {w : Width} (hw : w = .W32 ∨ w = .W64) {i : Nat} (hc : code[i]? = some (divDir w .rcx)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) {a b : Nat} (hax : reg st.data .rax = BitVec.ofNat 64 a) (hcx : reg st.data .rcx = BitVec.ofNat 64 b) (hdx : reg st.data .rdx = 0)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb0 : 0 < b) (h32 : w = .W32 → a < 2 ^ 32 ∧ b < 2 ^ 32) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + (i + 1)) ∧ reg s.data .rax = BitVec.ofNat 64 (a / b) ∧ reg s.data .rdx = BitVec.ofNat 64 (a % b) ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → reg s.data r = reg st.data r) ∧ (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) ∧ s.data.df = st.data.df) st := by
  obtain ⟨m1, pc1⟩ := st
  obtain rfl := hpc
  let env : Env := { wenv m1 [] [] with vars := fun j ↦ if j = 0 then udivW w (reg m1 .rax) (reg m1 .rcx) else umodW w (reg m1 .rax) (reg m1 .rcx) }
  have hm1 : Match env (init []) m1 := match_ofMachine_ro (regions := []) (vars := fun j ↦ if j = 0 then udivW w (reg m1 .rax) (reg m1 .rcx) else umodW w (reg m1 .rax) (reg m1 .rcx))
    (ro := []) (sregions := []) (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial trivial trivial trivial
  have hwf : env.WFRo := ⟨fun _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h, fun _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h,
    fun _ _ _ _ _ _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h⟩
  have hr0 : low w (reg m1 .rcx) ≠ 0 := by
    rw [show reg m1 .rcx = _ from hcx]
    rcases hw with rfl | rfl
    · exact ProverAsm.Commit.X64.Absorb.low32_ne (h32 rfl).2 hb0
    · rw [low_W64]; exact fun e ↦ absurd (SlotSlices.ofNat_inj (b := 0) hb (by decide) e) (by omega)
  have q : udivW w (reg m1 .rax) (reg m1 .rcx) = BitVec.ofNat 64 (a / b) ∧ umodW w (reg m1 .rax) (reg m1 .rcx) = BitVec.ofNat 64 (a % b) := by
    rw [show reg m1 .rax = _ from hax, show reg m1 .rcx = _ from hcx]
    rcases hw with rfl | rfl
    · have q := ProverAsm.Commit.X64.Absorb.div32_apply a b (h32 rfl).1 (h32 rfl).2
      rwa [ProverAsm.Commit.X64.Absorb.trunc32_apply (h32 rfl).1] at q
    · exact ProverAsm.Commit.X64.Absorb.div64_apply a b ha hb
  refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ .inl h) ((step_divAcc (Rd := x.rd bs) (Wr := x.wr bs) hw (i := 0) (j := 1) (placed_infix hp hc) hm1
    (by show low w (reg m1 .rdx) = 0; rw [show reg m1 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hr0 rfl rfl).toIn)) fun st2 ⟨p2, m2⟩ ↦ ?_
  refine ⟨p2, (m2.regs .rax (.var 0) rfl).trans q.1, (m2.regs .rdx (.var 1) rfl).trans q.2, fun r h1 h2 ↦ m2.regs r (.reg r) ?_, fun q ↦
    (m2.sameOutside_within hwf (lim := []) rfl) q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, m2.df⟩
  cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-! ## Segments -/

variable {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat} {st : MachineState}

/-- A run inside a segment, then the rest of the claim. -/
theorem go_run (h : Eventually (x.tr bs) (fun s ↦ x.stp s ∨ x.Go Mid End n bs s) st) : x.Go Mid End n bs st :=
  AllocGo.run ((run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1⟩)

/-- A run to a segment's end, then the rest of the claim from each state that the call allows. -/
theorem go_call (h : Eventually (x.tr bs) (fun s ↦ x.stp s ∨ AllocCall x.rt x.S x.tb x.RN x.WN x.m0 bs s fun bs' s' ↦ Mid bs' s'.data.dmem ∧ x.Go Mid End n bs' s') st) :
    x.Go Mid End (n + 1) bs st := by
  unfold Cx.Go
  rw [AllocGo]
  exact (run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1⟩

/-- The end of the claim's walk. -/
theorem go_end (h : Eventually (x.tr bs) (fun s ↦ x.stp s ∨ End bs s) st) : x.Go Mid End 0 bs st := by
  unfold Cx.Go
  rw [AllocGo]
  exact (run_kept h).monoR fun _ ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ⟨h2, h1⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
