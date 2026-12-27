module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps4

/-!
# `step_sums`' sums trampoline: a block's XORs

`s164`: from the calls' join to the XORs, their region the block's elements of the group's table. `s170`: the `64` XORs, then the next block, the
next group or the next task. `xorV`: an element with its three limbs XORed is the element's sum.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift OutAt)
open LeanVM.Parameters (E)

@[expose] public section

variable [Kraken.Labels]

/-- Before the XORs. -/
def P170 (L : Lay) (x : Ctx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InB x t G b g d ∧ g 56 = BitVec.ofNat 64 (b + 1) ∧ g 57 = x.y.elA (x.y.lo t + 64 * x.y.K * (b + 1)) ∧
    g 58 = x.y.elA (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1) ∧ x.Buffer t G b d ∧ OutF L x G (512 * t + 64 * b) g d

end

public section

/-! ## An element's XOR -/

/-- Limb `i` of an element. -/
def limb (e : E) (i : Nat) : UInt64 := (match i with | 0 => e.c0 | 1 => e.c1 | _ => e.c2).lane

theorem limb_word {d : DataMem} {a : BitVec 64} {e : E} (h : BytesAt d a e.toBytes) {i : Nat} (hi : i < 3) :
    WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (limb e i).toNat := by
  have hl : ∀ y : LeanVM.Parameters.K, y.toBytes.length = 8 := fun y ↦ by simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have key : ∀ {b : BitVec 64} {y : LeanVM.Parameters.K}, BytesAt d b y.toBytes → WordAt d b 8 y.lane.toNat := fun {b y} hy ↦
    wordAt_of_digits (by have := y.lane.toNat_lt; simpa using this) fun j hj ↦ by
      rw [hy j (by rw [hl]; exact hj)]
      refine congrArg some ?_
      have : y.toBytes[j]'(by rw [hl]; exact hj) = (ProverAsm.Statement.leBytes 8 y.lane.toNat)[j]'(by simpa [ProverAsm.Statement.leBytes] using hj) :=
        List.getElem_of_eq (leBytes_wordBytes _).symm _
      rw [this]
      simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  have e2 : e.toBytes = (e.c0.toBytes ++ e.c1.toBytes) ++ e.c2.toBytes := rfl
  have h0 := bytesAt_take h 8
  have h1 := bytesAt_take (bytesAt_drop h 8) 8
  have h2 := bytesAt_drop h 16
  rw [e2, List.append_assoc, List.take_left' (hl _)] at h0
  rw [e2, List.append_assoc, List.drop_left' (hl _), List.take_left' (hl _)] at h1
  rw [e2, List.drop_left' (by rw [List.length_append, hl, hl])] at h2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact key h0
  · exact key h1
  · exact key h2

/-- **An element whose three limbs are those of `e` and `f` XORed** is `e + f`. -/
theorem xorV {d : DataMem} {a : BitVec 64} {e f : E}
    (h : ∀ i < 3, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (BitVec.ofNat 64 (limb e i).toNat ^^^ BitVec.ofNat 64 (limb f i).toNat).toNat) :
    BytesAt d a (e + f).toBytes := by
  have hm : Mapped d a 24 := fun j hj ↦ by
    have := (h (j / 8) (by omega)).1 (j % 8) (Nat.mod_lt _ (by decide))
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  have hv : ∀ i < 3, UInt64.ofNat (wordOf d (a + BitVec.ofNat 64 (8 * i)) 8) = limb e i ^^^ limb f i := fun i hi ↦ by
    rw [(h i hi).2, BitVec.toNat_xor, toNat_ofNat_of (limb e i).toNat_lt, toNat_ofNat_of (limb f i).toNat_lt]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_xor, UInt64.toNat_ofNat_of_lt' (Nat.xor_lt_two_pow (limb e i).toNat_lt (limb f i).toNat_lt)]
  have he : eOf d a = e + f := by
    have h0 := hv 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
    unfold eOf
    rw [h0, show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, hv 1 (by decide), show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
      hv 2 (by decide)]
    rfl
  exact he ▸ bytesAt_eOf hm

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The XORs' region, in the buffer: byte `i` of it is byte `i % 24` of an element of task `t`. -/
theorem xreg (h : Ok L x) {t G b : Nat} {g : Nat → BitVec 64} {d : MachineData} (hI : InB x t G b g d) :
    ∀ i < L.xsz, ∃ e, x.y.lo t ≤ e ∧ e < x.y.hi t ∧ e < x.y.N ∧
      x.y.elA (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1) + BitVec.ofNat 64 i = x.y.elA e + BitVec.ofNat 64 (i % 24) := by
  intro i hi
  have hb := hI.hb
  have htab := (h.grp_mem hI.hG).2.2.1
  obtain ⟨hK, -, hx⟩ := lay_nums h.hL
  have hKK := h.K
  have hle : x.y.hi t ≤ x.y.N := by
    rw [← x.y.lo_tasks h.env.nLog9 h.env.n_pos]
    exact x.y.hi_le (h.t_lt hI.toAtT).1
  have hh : x.y.hi t = x.y.lo t + 512 * x.y.K := rfl
  have hb8 : 64 * x.y.K * b + x.y.K * 64 ≤ 512 * x.y.K := by
    calc 64 * x.y.K * b + x.y.K * 64 = 64 * x.y.K * (b + 1) := by ring
      _ ≤ 64 * x.y.K * 8 := Nat.mul_le_mul_left _ hb
      _ = 512 * x.y.K := by ring
  have hs : (x.y.grp G).1 + i / 24 < x.y.K * 64 := by rw [← hKK] at hx; omega
  refine ⟨x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + i / 24, by omega, by omega, by omega, ?_⟩
  rw [elA_add _ _ (i / 24), BitVec.add_assoc (x.y.elA _), ← BitVec.ofNat_add, Nat.div_add_mod]

variable {code : List Directive} (C : TrampCode L code)

include C

/-- **From the calls' join to the XORs.** -/
theorem s164 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c164 L) (PR L x t G b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c170 L) (P170 L x t G b) g' st') st := by
  obtain ⟨⟨hI, g56, g57, hbuf⟩, ho⟩ := hA.p
  have hB := hI.toBase
  have htab := (h.grp_mem hI.hG).2.2.1
  have hKK := h.K
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w164 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  let env := (c164 L).envAt k g st.data
  have hs : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hm.sameOutside_within hA.wf C.q164 q fun ⟨_, h, _⟩ ↦ by cases h
  obtain ⟨hB', hb⟩ := leafF h (g' := gOf (σXor L) env) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1
    (edge_lim C.ok_w164.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
  have g58 : gOf (σXor L) env 58 = x.y.elA (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1) := by
    show L.xb.eval env = _
    rcases h.hL with rfl | rfl
    · have e : (x.y.grp G).1 = 0 := by rw [hKK] at htab; exact Nat.lt_one_iff.mp htab
      show g 57 = _
      rw [g57, e, Nat.add_zero]
    · show BinOp.apply .add .W64 (g 57) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 44) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [g57, hI.g44, entry_val, elA_add _ _ (x.y.grp G).1]
  have g57' : gOf (σXor L) env 57 = x.y.elA (x.y.lo t + 64 * x.y.K * (b + 1)) := by
    show L.nx.eval env = _
    have e : ∀ n : Nat, n = 24 * (64 * x.y.K) → BinOp.apply .add .W64 (BitVec.ofNat 64 n) (g 57) = x.y.elA (x.y.lo t + 64 * x.y.K * (b + 1)) := fun n hn ↦ by
      rw [g57, Nat.mul_succ, ← Nat.add_assoc, elA_add _ _ (64 * x.y.K), hn, BitVec.add_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
    rcases h.hL with rfl | rfl
    · exact e 1536 (by rw [hKK]; rfl)
    · exact e 3072 (by rw [hKK]; rfl)
  have hreg := xreg h hI
  have hK := lay_nums h.hL
  have hBuf : ∀ i < L.xsz, x.Buf (gOf (σXor L) env 58 + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨e, -, -, he, e1⟩ := hreg i hi
    rw [g58, e1]
    exact x.y.elReg_buf he (x.y.elReg_of_lt (Nat.mod_lt _ (by decide)))
  have hf' : Fixed x.m0 (fsz L) (gOf (σXor L) env) := hA.fixed.of_low fun j hj ↦ by interval_cases j <;> rfl
  have hN := h.bufN
  have hnw : NoWrap (gOf (σXor L) env 58) L.xsz := by
    obtain ⟨e, -, -, he, e1⟩ := hreg 0 (by omega)
    obtain ⟨e', -, -, he', e2⟩ := hreg (L.xsz - 1) (by omega)
    have hle : 24 * (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1) + L.xsz ≤ 24 * x.y.N := by
      have e3 := e2
      rw [Layout.elA, Layout.elA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e3
      have hb8 := hI.hb
      have hle : x.y.hi t ≤ x.y.N := by
        rw [← x.y.lo_tasks h.env.nLog9 h.env.n_pos]
        exact x.y.hi_le (h.t_lt hI.toAtT).1
      have hh : x.y.hi t = x.y.lo t + 512 * x.y.K := rfl
      have h8 : 64 * x.y.K * b + 64 * x.y.K ≤ 512 * x.y.K := by
        calc 64 * x.y.K * b + 64 * x.y.K = 64 * x.y.K * (b + 1) := by ring
          _ ≤ 64 * x.y.K * 8 := Nat.mul_le_mul_left _ hb8
          _ = 512 * x.y.K := by ring
      have hx := hK.2.2
      rw [← hKK] at hx
      omega
    rw [g58, Layout.elA]
    unfold NoWrap at hN ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine .done _ ⟨_, edge (B := c170 L) hA hm hpc C.ok_w164 (fun _ h ↦ .inl h) ?_ (by rintro q ⟨⟩) rfl
    ⟨hI.step hB' fun j h1 h2 ↦ by interval_cases j <;> rfl, ?_, g57', g58, buffer_congr hb hbuf, fun q hq i hi ↦ (hs _).trans (ho q hq i hi)⟩⟩
  · -- the region is new, a part of the buffer
    have hrs : (c170 L).rs = rsB L ++ [(58, L.xsz)] := rfl
    intro r hr bb n hbb
    rcases h.regions hf' hB' hrs hbb with ⟨rfl, -⟩ | ⟨-, h11, -⟩ | ⟨-, j', hj, rfl⟩
    · omega
    · omega
    have hr11 : r = 11 := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    subst hr11
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    refine ⟨fun i hi ↦ ?_, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hn ↦ absurd (show 11 ∈ [11] by decide) hn, fun _ i hi ↦ .inl (.inl (hBuf i hi))⟩
    · obtain ⟨o, ho', e⟩ := eq_add_of_inRange (hBuf i hi)
      rw [hs]
      exact hA.kept _ (by rw [e]; exact h.bufM _ ho')
    · rcases h.regions hf' hB' hrs hb2 with ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, hn2, hR⟩ | ⟨h1, j2, hj2, -⟩
      · exact apart_of (by omega) (by omega) fun i hi i' hi' e ↦ (h.off _ (h.frameB hf' hi').1).2 (e ▸ hBuf i hi)
      · exact apart_of (by omega) hn2 fun i hi i' hi' e ↦ h.sep _ (hBuf i hi) (e ▸ hR i' hi')
      · have := (List.getElem?_eq_some_iff.mp hj2).1; simp at this; omega
  · show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 1) = _
    rw [g56, BitVec.ofNat_add]; simp [BinOp.apply, low_W64, ext_W64]

omit C in
/-- **The block's XORs**: the buffer after them is at the next block. -/
theorem xors (h : Ok L x) {t G b : Nat} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c170 L) (P170 L x t G b) g st) {S : SState} (hx : xorOk L S = true)
    (hm : Match ((c170 L).envAt k g st.data) S st1.data) :
    x.Buffer t G (b + 1) st1.data ∧ ∀ q, st1.data.dmem.get? q ≠ st.data.dmem.get? q → scratch x.m0 x.S q ∨ x.Buf q := by
  obtain ⟨hI, g56, g57, g58, hbuf, ho⟩ := hA.p
  unfold xorOk at hx
  rw [Bool.and_eq_true] at hx
  obtain ⟨hx1, hw⟩ := hx
  have hB := hI.toBase
  have hf := hA.fixed
  obtain ⟨-, eG, htab, -⟩ := h.grp_mem hI.hG
  have hKK := h.K
  obtain ⟨hK, -, hxs⟩ := lay_nums h.hL
  have hK2 : x.y.K = 1 ∨ x.y.K = 2 := by rw [hKK]; exact hK
  have hK0 : 0 < x.y.K := by omega
  have hN := h.bufN
  let env := (c170 L).envAt k g st.data
  have b0 : env.base 0 = g 17 := rfl
  have b11 : env.base 11 = g 58 := rfl
  -- a row's limb, before and after
  have hrow : ∀ q < 64, ∀ e : E, BytesAt st.data.dmem (g 58 + BitVec.ofNat 64 (24 * L.K * ProverAsm.Model.KeccakGkr.stepOf q)) e.toBytes →
      BytesAt st1.data.dmem (g 58 + BitVec.ofNat 64 (24 * L.K * ProverAsm.Model.KeccakGkr.stepOf q)) (e + x.y.foldV G (512 * t + 64 * b) q).toBytes := by
    intro q hq e he
    refine xorV fun i hi ↦ ?_
    have hx2 := List.all_eq_true.mp (List.all_eq_true.mp hx1 q (List.mem_range.mpr hq)) i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hx2
    have hR : ((c170 L).regions g)[11]? = some (g 58, L.xsz) := rfl
    have hby : ∀ j < 8, st1.data.dmem.get? (g 58 + BitVec.ofNat 64 ((xorW L q i).off + j)) = some (Sym.byteOf ((xorW L q i).v.eval env) j) := by
      intro j hj
      rw [hm.withKnownMemory.mem 11 (g 58) L.xsz hR _ (by have := hx2.1; rw [sizeAt_of hR] at this; omega)]
      unfold memByte
      rw [beq_iff_eq.mp (List.all_eq_true.mp hx2.2 j (List.mem_range.mpr hj))]
    have ev : (xorW L q i).v.eval env = BitVec.ofNat 64 (limb e i).toNat ^^^ BitVec.ofNat 64 (limb (x.y.foldV G (512 * t + 64 * b) q) i).toNat := by
      have l1 : (Sym.load 11 (24 * L.K * ProverAsm.Model.KeccakGkr.stepOf q + 8 * i) 8).eval env = BitVec.ofNat 64 (limb e i).toNat := by
        refine LibcWitness.load_of_wordAt ?_
        rw [b11, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact limb_word he hi
      have l2 : (Sym.load 0 (128 + L.d + 24 * q + 8 * i) 8).eval env = BitVec.ofNat 64 (limb (x.y.foldV G (512 * t + 64 * b) q) i).toNat := by
        refine LibcWitness.load_of_wordAt ?_
        rw [b0, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact limb_word (ho q hq) hi
      show BinOp.apply .xor .W64 _ _ = _
      rw [l1, l2]
      simp [BinOp.apply, low_W64, ext_W64]
    refine wordAt_of_digits (by have := (BitVec.ofNat 64 (limb e i).toNat ^^^ BitVec.ofNat 64 (limb (x.y.foldV G (512 * t + 64 * b) q) i).toNat).isLt; simpa using this)
      fun j hj ↦ ?_
    have := hby j hj
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, ← ev]
    refine this.trans ?_
    rw [Sym.byteOf, Nat.pow_mul]
  -- the bytes that no row writes
  have hsame : ∀ q, ¬ InLim env (limQ L) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hm.sameOutside_within hA.wf hw q hq
  have hlim : ∀ q, InLim env (limQ L) q → scratch x.m0 x.S q ∨ ∃ s < 64, ∃ o < 24, q = g 58 + BitVec.ofNat 64 (24 * L.K * s + o) := by
    rintro q ⟨r, hr, bb, sz, hreg, h1, h2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (h.limF hf (A := c170 L) (ex := [(58, L.xsz)]) rfl (lo := 0) (hi := 128) (by unfold fsz; omega)
        ⟨_, List.mem_singleton_self _, bb, sz, hreg, h1, h2⟩)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have e : bb = g 58 := (Prod.mk.inj (Option.some.inj (hreg.symm.trans (rfl : ((c170 L).regions g)[11]? = some (g 58, L.xsz))))).1
      subst e
      refine .inr ⟨s, List.mem_range.mp hs, q.toNat - (g 58).toNat - 24 * L.K * s, by simp only at h1 h2; omega, ?_⟩
      obtain ⟨o, -, e⟩ := addr_of_range (b := g 58) (a := q) (n := q.toNat - (g 58).toNat + 1) (by simp only at h1; omega) (by simp only at h1; omega)
      simp only at h1 h2
      apply BitVec.eq_of_toNat_eq
      have := q.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ + _) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  -- the rows' elements
  have hel : ∀ s, g 58 + BitVec.ofNat 64 (24 * L.K * s) = x.y.elA (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s) := fun s ↦ by
    rw [elA_add _ _ (x.y.K * s), g58, ← hKK]
    exact congrArg (fun n ↦ _ + BitVec.ofNat 64 n) (Nat.mul_assoc 24 x.y.K s)
  have hlo : ∀ s, (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s) % x.y.K = (x.y.grp G).1 ∧
      (x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s) / x.y.K = 512 * t + 64 * b + s := fun s ↦ by
    have e : x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s = (x.y.grp G).1 + x.y.K * (512 * t + 64 * b + s) := by
      rw [Layout.lo]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htab, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt htab, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  have hN24 : ∀ {e}, e < x.y.N → ∀ i < 24, 24 * e + i < 24 * x.y.N := fun he i hi ↦ by omega
  have hNle : x.y.lo t + 512 * x.y.K ≤ x.y.N := by
    rw [← x.y.lo_tasks h.env.nLog9 h.env.n_pos]
    exact x.y.hi_le (h.t_lt hI.toAtT).1
  have hb8 : 64 * x.y.K * b + 64 * x.y.K ≤ 512 * x.y.K := by
    have := hI.hb
    calc 64 * x.y.K * b + 64 * x.y.K = 64 * x.y.K * (b + 1) := by ring
      _ ≤ 64 * x.y.K * 8 := Nat.mul_le_mul_left _ this
      _ = 512 * x.y.K := by ring
  have hsN : ∀ s < 64, x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s < x.y.N := fun s hs ↦ by
    have : x.y.K * s + x.y.K ≤ x.y.K * 64 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
    omega
  refine ⟨x.y.bufAt_block hI.t1 hI.hG hI.hb hbuf (fun e he h1 h2 hr v hv ↦ ?_) (fun e he hn i hi ↦ hsame _ fun hq ↦ ?_), fun q hq ↦ ?_⟩
  · -- an element of the block, of the group's table
    rw [← eG] at hr
    obtain ⟨s, hs, rfl⟩ : ∃ s < 64, e = x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s := by
      refine ⟨e / x.y.K - (512 * t + 64 * b), ?_, ?_⟩
      · have h3 : e < x.y.K * (512 * t + 64 * b + 64) := by
          have : x.y.lo t + 64 * x.y.K * (b + 1) = x.y.K * (512 * t + 64 * b + 64) := by rw [Layout.lo]; ring
          omega
        have h4 := Nat.div_lt_of_lt_mul h3
        omega
      · have h3 : x.y.K * (512 * t + 64 * b) ≤ e := by
          have : x.y.lo t + 64 * x.y.K * b = x.y.K * (512 * t + 64 * b) := by rw [Layout.lo]; ring
          omega
        have h4 : 512 * t + 64 * b ≤ e / x.y.K := (Nat.le_div_iff_mul_le hK0).mpr (by rw [Nat.mul_comm]; exact h3)
        have h5 := Nat.div_add_mod e x.y.K
        rw [hr] at h5
        calc e = x.y.K * (e / x.y.K) + (x.y.grp G).1 := h5.symm
          _ = x.y.K * ((512 * t + 64 * b) + (e / x.y.K - (512 * t + 64 * b))) + (x.y.grp G).1 := by rw [Nat.add_sub_cancel' h4]
          _ = _ := by rw [Layout.lo]; ring
    have hq := ProverAsm.Model.KeccakGkr.stepInv_lt s
    have hst := ProverAsm.Model.KeccakGkr.stepOf_stepInv' hs
    have := hrow _ hq v (by rw [hst, hel]; exact hv)
    rw [hst, hel] at this
    have hGl : G < x.y.gs.length := hI.hG
    have ev : x.y.groupAt x.y.gs[G] ((x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s) / x.y.K) =
        x.y.foldV G (512 * t + 64 * b) (ProverAsm.Model.KeccakGkr.stepInv s) := by
      rw [(hlo s).2, ← eG, Layout.groupAt, Layout.foldV, show (512 * t + 64 * b + s) / 64 * 64 = 512 * t + 64 * b by omega,
        show (512 * t + 64 * b + s) % 64 = s by omega]
    rw [ev]
    exact this
  · -- a byte of another element
    rcases hlim _ hq with hs | ⟨s, hs, o, ho', e1⟩
    · exact (h.off _ (LibcWitness.scratch_scratchRet hs)).2 (x.y.elReg_buf he (x.y.elReg_of_lt hi))
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, hel, Layout.elA, Layout.elA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e1
      have := x.y.buf_inj hN (hN24 he i hi) (hN24 (hsN s hs) o ho') e1
      have ee : e = x.y.lo t + 64 * x.y.K * b + (x.y.grp G).1 + x.y.K * s := by omega
      have h64 : x.y.K * s + x.y.K ≤ x.y.K * 64 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
      refine hn ⟨by omega, ?_, by rw [← eG, ee]; exact (hlo s).1⟩
      rw [ee, Nat.mul_succ]
      omega
  · by_cases hl : InLim env (limQ L) q
    · rcases hlim q hl with hs | ⟨s, hs, o, ho', e1⟩
      · exact .inl hs
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, hel] at e1
        exact .inr (e1 ▸ x.y.elReg_buf (hsN s hs) (x.y.elReg_of_lt ho'))
    · exact absurd (hsame q hl) hq

/-- **The XORs**, then the next block, the next group or the next task. -/
theorem s170 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c170 L) (P170 L x t G b) g st) :
    Eventually tr (fun st' ↦ (b + 1 < 8 ∧ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c115 L) (P115 x t G (b + 1)) g' st') ∨
      (G + 1 < x.y.gs.length ∧ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c98 L) (P98 x t (G + 1)) g' st') ∨
      ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g' st') st := by
  obtain ⟨hI, g56, g57, g58, hbuf, ho⟩ := hA.p
  have hB := hI.toBase
  have hK := lay_nums h.hL
  have hKK := h.K
  have hL64 := h.nums.2.2.2.2
  have hG := hI.hG
  have hb8 := hI.hb
  let env := (c170 L).envAt k g st.data
  have hreg := xreg h hI
  have hrs : (c170 L).rs = rsB L ++ [(58, L.xsz)] := rfl
  have hBuf : ∀ i < L.xsz, regionsW x.y.reg x.y.tasks x.c (g 58 + BitVec.ofNat 64 i) ∧ x.Buf (g 58 + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨e, h1, h2, he, e1⟩ := hreg i hi
    rw [g58, e1]
    exact ⟨⟨t, hI.t1, hI.t2, (h.t_lt hI.toAtT).1, e, h1, h2, he, x.y.elReg_of_lt (Nat.mod_lt _ (by decide))⟩,
      x.y.elReg_buf he (x.y.elReg_of_lt (Nat.mod_lt _ (by decide)))⟩
  have hin : (c170 L).In x.Rd x.Wr g := h.cutIn (ex := [(58, L.xsz)]) hA.fixed hB rfl (fun r h0 h1 ↦ by
      show r ∈ roB
      interval_cases r <;> decide)
    fun r j n h11 hj i hi ↦ by
      have hr : r = 11 := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      subst hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨.inr (.inl (hBuf i hi).1), fun _ ↦ .inl (hBuf i hi).1⟩
  -- the writes of a leaf
  have hlX : ∀ a, InLim env (limX L) a → InLim env (limF L) a ∨ x.Buf a := by
    rintro a ⟨r, hr, bb, sz, hreg', h1, h2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl ⟨_, List.mem_singleton_self _, bb, sz, hreg', h1, h2⟩
    · rw [List.mem_singleton] at hr
      subst hr
      have e := Prod.mk.inj (Option.some.inj (hreg'.symm.trans (rfl : ((c170 L).regions g)[11]? = some (g 58, L.xsz))))
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by simp only at h1; omega) (show a.toNat < (g 58).toNat + L.xsz by simpa using h2)
      exact .inr (hBuf i hi).2
  have base : ∀ {S : SState} {st1 : MachineState} {g' : Nat → BitVec 64}, Match env S st1.data → writesWithin S (limX L) = true →
      (∀ j, 18 ≤ j → j < 39 → g' j = g j) → Base x g' st1.data := fun hm hw e ↦
    hB.step hA hm hw (fun a ha ↦ (hlX a ha).imp_left fun ha ↦ h.limF hA.fixed hrs (frame_le L).1 ha) e
  -- the last block
  have hlast : ∀ {v : Bool}, (SBool.not (.cmp .eq .W64 (.var 57) (.var 54))).eval env = v → v = decide (b + 1 < 8) := fun {v} hv ↦ by
    rw [← hv]
    show (!SBool.eval env _) = _
    rw [ev_eq]
    show (!decide (g 57 = g 54)) = _
    rw [g57, hI.g54]
    have hN := h.bufN
    have hNle : x.y.lo t + 512 * x.y.K ≤ x.y.N := by
      rw [← x.y.lo_tasks h.env.nLog9 h.env.n_pos]
      exact x.y.hi_le (h.t_lt hI.toAtT).1
    by_cases h7 : b + 1 < 8
    · rw [decide_eq_true h7, decide_eq_false fun e ↦ ?_]; · rfl
      have hlt : 64 * x.y.K * (b + 1) < 512 * x.y.K := by
        rcases hK.1 with e4 | e4 <;> rw [hKK, e4] <;> omega
      have := x.y.buf_inj (M := 24 * x.y.N) hN (a := 24 * (x.y.lo t + 64 * x.y.K * (b + 1))) (b := 24 * x.y.hi t) (by omega) ?_ e
      · unfold Layout.hi at this; omega
      · unfold Layout.hi
        rcases Nat.lt_or_ge (x.y.lo t + 512 * x.y.K) x.y.N with hc | hc
        · omega
        · exfalso
          -- the buffer's end is not one of its addresses
          have hcN : x.y.lo t + 512 * x.y.K = x.y.N := by omega
          have e' := congrArg (· - x.y.buf) e
          simp only [Layout.elA, Layout.hi, hcN] at e'
          rw [BitVec.add_comm x.y.buf, BitVec.add_comm x.y.buf, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at e'
          have h24 := h.nums.2.2.1
          have e24 : 24 * x.y.K * x.y.n = 24 * x.y.N := by rw [Layout.N, Nat.mul_assoc]
          have := ofNat_inj (by omega) (by omega) e'
          omega
    · have e8 : b + 1 = 8 := by omega
      rw [decide_eq_false h7, decide_eq_true ?_]; · rfl
      rw [Layout.hi, e8]
      exact congrArg _ (by ring)
  have hgrp : ∀ {v : Bool}, (SBool.not (.cmp .eq .W64 (.var 48) (.var 53))).eval env = v → v = decide (G + 1 < x.y.gs.length) := fun {v} hv ↦ by
    rw [← hv]
    show (!SBool.eval env _) = _
    rw [ev_eq]
    show (!decide (g 48 = g 53)) = _
    rw [hI.g48, hI.g53]
    by_cases h7 : G + 1 < x.y.gs.length
    · rw [decide_eq_true h7, decide_eq_false fun e ↦ by have := ofNat_inj (by omega) hL64 e; omega]; rfl
    · rw [decide_eq_false h7, decide_eq_true (by rw [show G + 1 = x.y.gs.length by omega])]; rfl
  refine At2.walkR hl hp hA hin C.w170 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have h7 : b + 1 < 8 := of_decide_eq_true (hlast hc.1).symm
    have hB' := base (g' := gOf [] env) hm (edge_lim C.ok_w170_block.1) fun _ _ _ ↦ rfl
    have hI' := hI.step hB' fun _ _ _ ↦ rfl
    exact .done _ (.inl ⟨h7, _, edge (B := c115 L) hA hm hpc C.ok_w170_block hlX (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hI' with hb := h7 }, g56, g57, (xors h hA C.xor0 hm).1⟩⟩)
  · rintro st1 ⟨hm, hc, hpc⟩
    have h8 : b + 1 = 8 := by have := of_decide_eq_false (hlast hc.2.1).symm; omega
    have h7 : G + 1 < x.y.gs.length := of_decide_eq_true (hgrp hc.1).symm
    have hB' := base (g' := gOf σNextG env) hm (edge_lim C.ok_w170_group.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
    have g40 : gOf σNextG env 40 = x.y.gp + BitVec.ofNat 64 (24 * (G + 1)) := by
      show BinOp.apply .add .W64 (g 35) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 48) (BinOp.apply .mul .W64 (g 48) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [hI.g48, hB.g35, entry_val]
    have hb1 := (xors h hA C.xor1 hm).1
    rw [h8] at hb1
    have hg := h.env.groups.1
    refine .done _ (.inr (.inl ⟨h7, _, edge (B := c98 L) hA hm hpc C.ok_w170_group hlX ?_ ?_ rfl
      ⟨{ hB' with t1 := hI.t1, t2 := hI.t2, g50 := hI.g50, g51 := hI.g51, g52 := hI.g52, hG := h7, g45 := hI.g48, g53 := hI.g53, g54 := hI.g54,
                  g55 := hI.g55 }, g40, x.y.bufAt_nextGroup hb1⟩⟩))
    · refine h.freshRo (hA.fixed.of_low fun j hj ↦ by interval_cases j <;> rfl) hB' (j := 40) (n := 24) rfl rfl rfl (by decide) ?_ fun i hi ↦ ?_
      · rw [g40]
        unfold NoWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [g40]
        exact (h.grpWords h7 hB').2.2.2 i hi
    · intro q hq
      rw [List.mem_singleton.mp hq]
      show BinOp.apply .add .W64 (g 35) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 48) (BinOp.apply .mul .W64 (g 48) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = gOf σNextG env 40 + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
  · rintro st1 ⟨hm, hc, hpc⟩
    have h8 : b + 1 = 8 := by have := of_decide_eq_false (hlast hc.2.1).symm; omega
    have h7 : G + 1 = x.y.gs.length := by have := of_decide_eq_false (hgrp hc.1).symm; omega
    have hB' := base (g' := gOf [] env) hm (edge_lim C.ok_w170_task.1) fun _ _ _ ↦ rfl
    have hb1 := (xors h hA C.xor1 hm).1
    rw [h8] at hb1
    have hb2 := x.y.bufAt_nextGroup hb1
    rw [h7] at hb2
    exact .done _ (.inr (.inr ⟨_, edge (B := c15 L) hA hm hpc C.ok_w170_task hlX (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hB' with t1 := hI.t1, t2 := hI.t2, g50 := hI.g50 }, x.y.bufAt_nextTask hI.t1 hb2⟩⟩))

end

end ProverX64V3Clmul.KeccakGkr.StepSums
