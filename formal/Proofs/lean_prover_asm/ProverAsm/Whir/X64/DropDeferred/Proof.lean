module

public import ProverAsm.Whir.X64.DropDeferred.Facts
public meta import ProverAsm.Whir.X64.DropDeferred.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchDeferredRingSwitchOutputMap

/-!
# The drop of the deferred ring-switch outputs, x86v3clmul: the proof

- `wEntry`, `wHead`, `wPost`: the walks, their leaves checked by the kernel;
- `entry_at`: the entry's cut holds at the entry;
- `ret_exit`, `tail_exit`: the return, and the tail call of `free` on the iterator's buffer;
- `head_edge`, `call_edge`: to the loop's head, and the call of `free` on an output's `point`;
- `entry_step`, `head_step`, `post_step`, `loop_spec` (by the measure of the outputs left);
- **`drop_spec`**: `FreeSpec rt S → Placed code k → DropSpec rt S`.
-/

namespace ProverAsm.Whir.X64.DropDeferred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Whir.DropDeferred
open ProverAsm.Ntt.X64.RebuildNext (usize_load usize_off0 inRange_of_lt toNat_off)
open ProverX64V3Clmul.Whir.RingSwitchDeferredRingSwitchOutputMap (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wHead := run code (jumpTable code) cuts head.i head.S
sym_walk wPost := run code (jumpTable code) cuts post.i post.S

/-! ## The facts at the cuts -/

/-- At the entry: the runtime as `St` has it after no output. -/
def Pe (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun _ d => St c 0 d

/-- **At the loop's head**: `r` outputs left (ghost 31), the output `len - r`'s `point` header
(region 3, ghost 29) and R14 (ghost 30) 8 past it, the runtime after the outputs before it. -/
def PH (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  1 ≤ (g 31).toNat ∧ (g 31).toNat ≤ c.len ∧
    g 30 = off c.x.cur (elemSize * (c.len - (g 31).toNat) + 8) ∧
    g 29 = off c.x.cur (elemSize * (c.len - (g 31).toNat)) ∧ St c (c.len - (g 31).toNat) d

/-- **After `free`**: as at the head, the runtime after the output `len - r` too. -/
def PP (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  1 ≤ (g 31).toNat ∧ (g 31).toNat ≤ c.len ∧
    g 30 = off c.x.cur (elemSize * (c.len - (g 31).toNat) + 8) ∧
    St c (c.len - (g 31).toNat + 1) d

/-- Before a call: no heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-! ## Words and the count -/

/-- `rustc`'s division by `4656` of a multiple of it. -/
theorem count_eq {len : Nat} (h : 4656 * len < 2 ^ 64) :
    (BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 8114031757507981467)
      (BitVec.ofNat 64 (4656 * len))) (BitVec.ofNat 64 11)).toNat = len := by
  simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.setWidth_eq]
  have hu : ∀ x : BitVec 64, x.unsigned = (x.toNat : Int) := fun x => rfl
  rw [hu, hu, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    show (11 % 2 ^ 64 % 2 ^ 8 &&& 63 : Nat) = 11 from rfl, ← Int.natCast_mul,
    ← Int.natCast_shiftRight, BitVec.ofInt_natCast]
  show ((BitVec.ofNat 64 _) >>> 11).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show 8114031757507981467 % 2 ^ 64 = 8114031757507981467 from rfl,
    show 8114031757507981467 * (4656 * len) = 2 ^ 75 * len + 784 * len by ring]
  have hq : (2 ^ 75 * len + 784 * len) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul]
  omega

/-- A word in memory, loaded. -/
theorem load_of [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hr : env.regions[r]? = some (b, n)) (hw : UsizeAt env.mem0 (off b o) v) :
    env.load r o 8 = BitVec.ofNat 64 v :=
  usize_load (by rw [Env.base_eq hr]; exact hw)

section
variable {c : Call}

/-- A byte of a range of region 0, the frame, is a byte of a clean region below its return
address. -/
theorem inLim_frame {env : Env} {L : List (Nat × Nat × Nat)}
    (hL : ∀ q ∈ L, q.1 = 0 ∧ q.2.2 ≤ 48) (h0 : env.regions[0]? = some (c.base, 56))
    {a : BitVec 64} (h : InLim env L a) :
    c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 48 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hL q hq
  rw [hq0, h0] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  omega

/-- A byte of the frame below its return address is clean. -/
theorem frame_clean_byte [Kraken.Labels] (he : Entry c) {a : BitVec 64}
    (h : c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 48) :
    ∃ b n i, Clean c b n ∧ i < n ∧ a = b + BitVec.ofNat 64 i :=
  frame_byte he (lo := 0) (hi := 48) (by decide) (by omega) (by omega)

/-- A byte of the frame below its return address is on the stack of `S + 48` bytes. -/
theorem frame_scratch [Kraken.Labels] (he : Entry c) {a : BitVec 64}
    (h : c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 48) : scratch c.m0 c.n a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  unfold scratch
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

/-- The outer memory is the runtime's, on the stack, or a `point` block. -/
theorem out_post [Kraken.Labels] (he : Entry c) {a : BitVec 64} (h : Out c a) :
    c.σ.own a ∨ scratch c.m0 c.n a ∨ ∃ b ∈ blocks c.x, InRange b.1 b.2 a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  rcases h with h | h | ⟨b, hb, h⟩
  · exact .inl h
  · refine .inr (.inl ?_)
    unfold scratch
    rw [inRange_iff (by rw [h3]; omega), h3] at h
    rw [inRange_iff (by rw [h3]; omega), h3]
    omega
  · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h⟩)

/-- A word of a clean region apart from the frame, where memory changed only in the frame's
first 48 bytes, the outer memory and where the entry had no data memory. -/
theorem keep_clean {d : DataMem} {env : Env} {L : List (Nat × Nat × Nat)}
    (hs : SameOutside c.m0.dmem d (fun q => InLim env L q ∨ Out c q ∨ Unm c.m0 q))
    (hL : ∀ q ∈ L, q.1 = 0 ∧ q.2.2 ≤ 48) (h0 : env.regions[0]? = some (c.base, 56))
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) (hfr : Apart b n c.base 56) {o v : Nat}
    (ho : o + 8 ≤ n) (hw : UsizeAt c.m0.dmem (off b o) v) : UsizeAt d (off b o) v := by
  have hnw := hc.1
  unfold NoWrap at hnw
  refine ProverAsm.Ntt.X64.RebuildNext.UsizeAt.keep hw hs fun i hi h => ?_
  rw [addr_add] at h
  rcases h with h | h | h
  · have := inLim_frame hL h0 h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    unfold Apart at hfr
    omega
  · exact hc.2.2 _ (by omega) h
  · have := hc.2.1 (o + i) (by omega)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

end

section
variable [Host] {k : Nat} {c : Call}

/-- The frame memory at a cut and after a leaf, as `keep_clean` reads it. -/
theorem leaf_same {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) :
    SameOutside c.m0.dmem st'.data.dmem
      (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ Out c q ∨ Unm c.m0 q) :=
  (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun q h => by
    rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (inLim_append.mpr (.inr h))

/-- The base regions' ghosts at a cut: the frame, the iterator, the GOT slot. -/
theorem base_ghosts {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hlab : A.labels = [(gotLabel "free", 2)])
    (h2 : (A.envAt k g st.data).regions[2]? = some (g 18, 8)) :
    g 17 = c.base ∧ g 5 = c.it ∧ g 18 = gotAddr "free" := by
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, ?_⟩
  have := hA.m.labels (gotLabel "free") 2 (by simp [Cut2.S, init, hlab])
  rwa [Env.base_eq h2] at this

/-- The regions of a cut whose regions are the base ones then `more`. -/
theorem regions_base {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) (hlab : A.labels = [(gotLabel "free", 2)]) :
    (A.envAt k g st.data).regions =
      [(c.base, 56), (c.it, 32), (gotAddr "free", 8)] ++ more.map fun p => (g p.1, p.2) := by
  obtain ⟨h17, h5, h18⟩ := base_ghosts hA hlab (by
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, hrs]; rfl)
  show A.regions g = _
  simp [Cut.regions, hrs, baseRs, h17, h5, h18]

omit [Host] in
theorem isNone_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64}
    (h : (d1.get? a).isNone) : (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
theorem sub_toNat {x : BitVec 64} {s : Nat} (h : s ≤ x.toNat) :
    (x - BitVec.ofNat 64 s).toNat = x.toNat - s := by
  have := x.isLt
  have hs : s < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := s) hs]
  omega

omit [Host] in
theorem off_add (b : BitVec 64) (a o : Nat) : off (off b a) o = off b (a + o) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

/-- Memory at a cut, as `keep_clean` reads it. -/
theorem cut_same {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) :
    SameOutside c.m0.dmem st.data.dmem
      (fun q => InLim (A.envAt k g st.data) A.dirty q ∨ Out c q ∨ Unm c.m0 q) :=
  hA.frame.mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl h
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- The iterator's words at a cut. -/
theorem it_words (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 48)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 56))
    (h1 : (A.envAt k g st.data).regions[1]? = some (c.it, 32)) :
    (A.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 c.x.buf.toNat ∧
      (A.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 c.x.cur.toNat ∧
      (A.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 c.x.cap ∧
      (A.envAt k g st.data).load 1 24 8 =
        BitVec.ofNat 64 (off c.x.cur (elemSize * c.len)).toNat := by
  obtain ⟨i0, i8, i16, i24, -⟩ := he.iter
  have kw : ∀ {o v}, o + 8 ≤ 32 → UsizeAt c.m0.dmem (off c.it o) v →
      (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := fun ho hw =>
    load_of h1 (keep_clean (cut_same hA) hAd h0 he.it_clean (he.apart_frame he.itOff) ho hw)
  exact ⟨kw (by decide) (usize_off0 i0), kw (by decide) i8, kw (by decide) i16, kw (by decide) i24⟩

/-- An output's `point` header at a cut whose region 3 is it. -/
theorem elem_words (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 48)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 56)) {i : Nat} (hi : i < c.len)
    (h3 : (A.envAt k g st.data).regions[3]? = some (off c.x.cur (elemSize * i), 16)) :
    (A.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (c.x.rest[i]'hi).cap ∧
      (A.envAt k g st.data).load 3 8 8 = BitVec.ofNat 64 (c.x.rest[i]'hi).ptr.toNat := by
  obtain ⟨-, -, -, -, hel⟩ := he.iter
  have kw : ∀ {o v}, o + 8 ≤ 16 → UsizeAt c.m0.dmem (off (off c.x.cur (elemSize * i)) o) v →
      (A.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := fun ho hw =>
    load_of h3 (keep_clean (cut_same hA) hAd h0 (he.elem_clean hi) (he.elem_frame hi) ho hw)
  exact ⟨kw (by decide) (usize_off0 (hel i hi).1),
    kw (by decide) (by rw [off_add]; exact (hel i hi).2)⟩

/-- The return address is as at the entry, where memory changed only in the frame's first 48
bytes, the outer memory and where the entry had no data memory. -/
theorem ret_same (he : Entry c) {d : DataMem} {env : Env} {L : List (Nat × Nat × Nat)}
    (hs : SameOutside c.m0.dmem d (fun q => InLim env L q ∨ Out c q ∨ Unm c.m0 q))
    (hL : ∀ q ∈ L, q.1 = 0 ∧ q.2.2 ≤ 48) (h0 : env.regions[0]? = some (c.base, 56)) :
    word d (rspOf c.m0) = word c.m0.dmem (rspOf c.m0) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  have hc := he.frame_clean
  unfold word
  rw [loadInt_congr fun i hi => ?_]
  have hb : rspOf c.m0 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (48 + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), h4]
    omega
  rw [hb]
  refine hs _ fun h => ?_
  rcases h with h | h | h
  · have := inLim_frame hL h0 h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  · exact hc.2.2 _ (by omega) h
  · have := hc.2.1 (48 + i) (by omega)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-! ## The exits -/

/-- **The return**: the iterator owned no buffer and every output was dropped. -/
theorem ret_exit (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 48)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 56)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 48)
    (hok : exitOk frameSize A.toCut S (.var 16) lim = true) (hSt : St c c.len st.data)
    (hcap : c.x.cap = 0) : Done c st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hlim : writesWithin S lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hAL : ∀ q ∈ A.dirty ++ lim, q.1 = 0 ∧ q.2.2 ≤ 48 := fun q hq =>
    (List.mem_append.mp hq).elim (hAd q) (hl q)
  obtain ⟨σj, hinv, hla, hlive, hown⟩ := hSt.keep (hm.sameOutside_within hA.wf hlim)
    fun a ha => frame_clean_byte he (inLim_frame hl h0 ha)
  refine ⟨e1, e2, σj, ⟨e3, hinv, hla, e4.mono fun a h => ?_, fun p hp => ?_⟩, ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (frame_scratch he (inLim_frame hAL h0 h)))
    · exact h.elim
    · rcases out_post he h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hown p hp with h | h | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h⟩)
  · rw [hlive, show c.len = c.x.rest.length from rfl, List.take_length]
    simp [blocks, bufBlock, hcap]

/-- **The tail call of `free`** on the iterator's buffer: every output was dropped. -/
theorem tail_exit (hfree : FreeSpec c.rt c.S) (he : Entry c) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 48)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 56))
    (h1 : (A.envAt k g st.data).regions[1]? = some (c.it, 32)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Kraken.Labels.label! "free")
    (hrsp : S.reg .rsp = some (.ptr 0 48)) (hrdi : S.reg .rdi = some (.load 1 0 8))
    (hcs : [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 48)
    (hlim : writesWithin S lim = true) (hSt : St c c.len st.data) (hcap : c.x.cap ≠ 0) :
    Eventually (step1 Host.exe) (Done c) st' := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hS : c.n = 48 + c.S := rfl
  have hS' : dropStack c.S = 48 + c.S := rfl
  have hAL : ∀ q ∈ A.dirty ++ lim, q.1 = 0 ∧ q.2.2 ≤ 48 := fun q hq =>
    (List.mem_append.mp hq).elim (hAd q) (hl q)
  have hso := leaf_same hA hm hlim
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨σj, hinv, hla, hlive, hown⟩ := hSt.keep (hm.sameOutside_within hA.wf hlim)
    fun a ha => frame_clean_byte he (inLim_frame hl h0 ha)
  have hrsp' : rspOf st'.data = rspOf c.m0 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    exact (eval_ptr (sz := 56) h0 48).trans (BitVec.sub_add_cancel _ _)
  have hregs : ∀ q, calleeSaved q = true → st'.data.regs.get64 q = c.m0.regs.get64 q := by
    intro q hq
    simp only [List.all_eq_true, beq_iff_eq] at hcs
    rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q
  obtain ⟨wb, -, -, -⟩ := it_words he hA hAd h0 h1
  have hrdi' : reg st'.data .rdi = c.x.buf := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).load 1 0 8 = _
    rw [wb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbufm : (c.x.buf, elemSize * c.x.cap) ∈ blocks c.x := by simp [blocks, bufBlock, hcap]
  obtain ⟨hlv, hnz, -⟩ := he.blk _ hbufm
  have hmem : (c.x.buf, elemSize * c.x.cap) ∈ σj.live := by
    rw [hlive, show c.len = c.x.rest.length from rfl, List.take_length]
    exact mem_foldl_erase hlv (buf_fresh he.nodup hcap)
  have hstk : ∀ p, (rspOf c.m0).toNat - c.n ≤ p.toNat ∧ p.toNat < (rspOf c.m0).toNat + 8 →
      ¬σj.own p := fun p hp h => by
    obtain ⟨n1, n2, n3⟩ := he.stack_byte hp
    rcases hown p h with h | h | ⟨b, hb, h⟩
    · exact n1 h
    · exact n2 h
    · exact n3 b hb h
  have hpre : RtPre c.rt c.S σj st'.data := by
    refine ⟨⟨by rw [hrsp']; omega, by rw [hrsp']; omega, fun i hi => ?_⟩, hinv, hla, fun p hp => ?_⟩
    · have he' : rspOf st'.data - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i =
          rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (48 + i) := by
        rw [hrsp']
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [sub_toNat (by omega)]; omega),
          toNat_add_ofNat _ _ (by rw [r3]; omega), r3, sub_toNat (by omega)]
        omega
      rw [he']
      exact hk _ (he.stack.2.2 _ (by omega))
    · unfold scratch at hp
      rw [hrsp', inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega)] at hp
      exact hstk p (by omega)
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.bind (hfree σj (elemSize * c.x.cap) d ⟨hpre, .inr (by rw [hrdi']; exact hmem)⟩)
    fun s ⟨hpc2, hsp2, σ', hpost⟩ => .done _ ?_
  rcases hpost with ⟨h0', -⟩ | ⟨-, hrt, hlive'⟩
  · exact (hnz (hrdi'.symm.trans h0')).elim
  rw [hrdi'] at hrt hlive'
  refine ⟨?_, ?_, σ', ⟨⟨fun q hq => (hrt.1.1 q hq).trans (hregs q hq), hk.trans hrt.1.2⟩,
    hrt.2.1, hrt.2.2.1, (hso.trans hrt.2.2.2.1).mono fun a h => ?_, fun p hp => ?_⟩, ?_⟩
  · rw [hpc2, retOf_eq_word, retOf_eq_word, hrsp']
    simp only at hso
    rw [ret_same he hso hAL h0]
  · rw [hsp2]; simp only at hrsp' ⊢; rw [hrsp']
  · rcases h with (h | h | h) | h | h | h | h
    · exact .inr (.inl (frame_scratch he (inLim_frame hAL h0 h)))
    · rcases out_post he h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · rcases hown a h with h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl ⟨b, List.mem_append_left _ hb, h⟩))
    · refine .inr (.inl ?_)
      unfold scratch at h ⊢
      simp only at h hrsp'
      rw [hrsp', inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega)] at h
      rw [inRange_iff (by rw [r3]; omega), r3]
      omega
    · exact .inr (.inr (.inl ⟨_, hbufm, h⟩))
    · exact .inr (.inr (.inr (isNone_of_kept hk h)))
  · rcases hrt.2.2.2.2 p hp with h | h | h
    · rcases hown p h with h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h⟩)
    · exact .inr (.inl (isNone_of_kept hk h))
    · exact .inr (.inr ⟨_, hbufm, h⟩)
  · rw [hlive', hlive, show c.len = c.x.rest.length from rfl, List.take_length]
    simp [blocks, bufBlock, hcap, List.foldl_append]

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev gE (c : Call) : Nat → BitVec 64 := entryG c.m0 frameSize (gotLabs ["free"])

theorem entry_regions (c : Call) :
    entry.regions (gE c) = [(c.base, 56), (c.it, 32), (gotAddr "free", 8)] := by
  have g17 : gE c 17 = c.base := by unfold gE; rw [entryG_low (by decide)]; rfl
  have g5 : gE c 5 = c.it := by
    unfold gE; rw [entryG_low (by decide)]; exact fixedG_reg c.m0 _ .rdi
  have g18 : gE c 18 = gotAddr "free" := by
    unfold gE entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl
  show [(gE c 17, 56), (gE c 5, 32), (gE c 18, 8)] = _
  rw [g17, g5, g18]

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 frameSize (Out c) NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hreg := entry_regions c
  have get : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (entry.regions (gE c))[r]? = some (b, n) →
      Clean c b n := by
    intro r b n h
    rw [hreg] at h
    rcases r with _ | _ | _ | r
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm; exact he.frame_clean
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm; exact he.it_clean
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm; exact he.got_clean
    · simp at h
  refine At2.entry2 (rest := [(Reg64.rdi.idx, 32)]) (labs := gotLabs ["free"])
    (lw := gotWords 1 ["free"]) (ret := 0) (ro := gotRo 1 1)
    ⟨fun r b n hr => (get hr).1, fun r b n hr i hi => (get hr).2.1 i hi, ?_⟩
    (entryGot_words (rest := [(Reg64.rdi.idx, 32)]) (syms := ["free"]) (ret := 0)
      fun _ hl _ hi => he.got.byte hl hi)
    (fun r b n hr i hi => (get hr).2.2 i hi)
    ⟨c.σ, he.inv, he.liveApart, by simp [pointBlocks], fun p h => .inl h⟩
  intro r r' b b' n n' hro hne hb hb'
  change (entry.regions (gE c))[r]? = _ at hb
  change (entry.regions (gE c))[r']? = _ at hb'
  rw [hreg] at hb hb'
  have hr2 : r ≠ 2 := by rintro rfl; exact hro (show 2 ∈ [2] from List.mem_singleton_self _)
  have hfi := he.apart_frame he.itOff
  have hfg := he.got_frame
  have hig := he.it_got
  unfold Apart at hfi hfg hig
  rcases r with _ | _ | _ | r <;> rcases r' with _ | _ | _ | r' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb hb' <;>
    first
    | exact absurd rfl hne
    | exact absurd rfl hr2
    | (obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb'; omega)

/-! ## The edges -/

omit [Host] in
theorem off_back (b : BitVec 64) (a : Nat) :
    off b (a + 8) + BitVec.ofNat 64 18446744073709551608 = off b a + BitVec.ofInt 64 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

omit [Host] in
theorem off_eight (b : BitVec 64) (a : Nat) :
    off b (a + 8) = off b a + BitVec.ofInt 64 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- **An edge to the loop's head**: the output `i`'s `point` header, `len - i` outputs left, the
runtime after the outputs before it. -/
theorem head_edge (he : Entry c) {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ more) (hlab : A.labels = [(gotLabel "free", 2)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + head.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A head 3 S lim = true)
    (hcovd : (A.dirty ++ lim).all (covered σ [] A head) = true)
    (hσ : ∀ j, j < 29 → gOf σ (A.envAt k g st.data) j = g j) {i : Nat} (hi : i < c.len)
    (h29 : gOf σ (A.envAt k g st.data) 29 = off c.x.cur (elemSize * i))
    (h30 : gOf σ (A.envAt k g st.data) 30 = off c.x.cur (elemSize * i + 8))
    (h31 : (gOf σ (A.envAt k g st.data) 31).toNat = c.len - i) (hSt : St c i st'.data) :
    At2 k c.m0 frameSize (Out c) NoH head (PH c) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨g17, g5, g18⟩ := base_ghosts hA hlab (by
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, hrs]; rfl)
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : head.regions (gOf σ (A.envAt k g st.data)) =
      [(c.base, 56), (c.it, 32), (gotAddr "free", 8), (off c.x.cur (elemSize * i), 16)] := by
    show [(gOf σ (A.envAt k g st.data) 17, 56), (gOf σ (A.envAt k g st.data) 5, 32),
      (gOf σ (A.envAt k g st.data) 18, 8), (gOf σ (A.envAt k g st.data) 29, 16)] = _
    rw [hσ 17 (by decide), hσ 5 (by decide), hσ 18 (by decide), h29, g17, g5, g18]
  have hc := he.elem_clean hi
  refine hA.next hm hpc hok (fun r hr b n hb => ?_) (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (fun _ _ => rfl) hcovd (h.elim id False.elim))) ?_
  · rw [hreg] at hb
    rcases r with _ | _ | _ | _ | r
    · omega
    · omega
    · omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
      refine ⟨fun j hj => hk _ (hc.2.1 j hj), hc.1, fun r2 b2 n2 hne hb2 hro => ?_,
        fun _ => hc.2.2, fun h => by simp [head] at h⟩
      rw [hreg] at hb2
      rcases r2 with _ | _ | _ | _ | r2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
        exact he.elem_frame hi
      · exact absurd hro (by simp [head])
      · exact absurd hro (by simp [head])
      · exact absurd rfl hne
      · simp at hb2
    · simp at hb
  · have hb3 : (head.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 3 =
        off c.x.cur (elemSize * i) :=
      Env.base_eq (n := 16) (by show (head.regions _)[3]? = _; rw [hreg]; rfl)
    simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hb3]
      show gOf σ (A.envAt k g st.data) 30 + _ = _
      rw [h30]
      exact off_back _ _
    · rw [hb3]
      show gOf σ (A.envAt k g st.data) 30 = _
      rw [h30]
      exact off_eight _ _
  · have e : c.len - (gOf σ (A.envAt k g st.data) 31).toNat = i := by omega
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> rw [e]
    · exact h30
    · exact h29
    · exact hSt

/-- The ghosts of `σNext`, from a cut at the output `i`. -/
theorem next_ghosts {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {i : Nat}
    (h30 : g 30 = off c.x.cur (elemSize * i + 8)) (h31 : (g 31).toNat = c.len - i)
    (hi : i + 1 < c.len) :
    gOf σNext (A.envAt k g d) 29 = off c.x.cur (elemSize * (i + 1)) ∧
      gOf σNext (A.envAt k g d) 30 = off c.x.cur (elemSize * (i + 1) + 8) ∧
      (gOf σNext (A.envAt k g d) 31).toNat = c.len - (i + 1) ∧
      ∀ j, j < 29 → gOf σNext (A.envAt k g d) j = g j := by
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 4648) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h30]
    apply BitVec.eq_of_toNat_eq
    simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat, elemSize, Width.bits]
    omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 4656) (g 30) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h30]
    apply BitVec.eq_of_toNat_eq
    simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat, elemSize, Width.bits]
    omega
  · show (BinOp.apply .sub .W64 (g 31) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [sub_toNat (by omega), h31]
    omega
  · simp only [gOf, sv, σNext, List.lookup_cons, beq_false_of_ne (show j ≠ 29 by omega),
      beq_false_of_ne (show j ≠ 30 by omega), beq_false_of_ne (show j ≠ 31 by omega)]
    rfl

end

end

end ProverAsm.Whir.X64.DropDeferred
