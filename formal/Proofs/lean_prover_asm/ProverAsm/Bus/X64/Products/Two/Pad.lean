module

public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Grow
import ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Cuts
import ProverAsm.Bus.X64.Products.Two.Walks
import ProverAsm.Bus.X64.Products.Two.Model
import all ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.One.Nodes
import all ProverAsm.Bus.X64.Products.One.Nodes
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import all ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A step of two levels: a level is padded with ones (2074 to 2121, and its two copies)

- `round_eval`: the length as a multiple of four. `one_seen`: the constant one in memory.
- `fill`: the missing ones are written after the stored scalars.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.One (oneL one_words)
open ProverAsm.Bus.X64.Products.Begin (add64 mul64 ofNat_word sub_ofNat)
open ProverAsm.Bus.X64.Products.Round (shl_apply)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The mask of the multiples of four. -/
theorem and_four {x : Nat} (h : x < 2 ^ 60) : x &&& 1152921504606846972 = 4 * (x / 4) := by
  have h1 : (x &&& 1152921504606846972) / 2 ^ 2 = x / 4 := by
    rw [Nat.and_div_two_pow, show 1152921504606846972 / 2 ^ 2 = 2 ^ 58 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : (x &&& 1152921504606846972) % 2 ^ 2 = 0 := by
    rw [Nat.and_mod_two_pow, show 1152921504606846972 % 2 ^ 2 = 0 by decide, Nat.and_zero]
  omega

/-- **The length as a multiple of four**, as the code computes it. -/
theorem round_eval [Kraken.Labels] {env : Env} {n : Nat} (h0 : 0 < n) (hn : n < 2 ^ 58) (h : env.vars 24 = BitVec.ofNat 64 n) : roundS.eval env = BitVec.ofNat 64 (n + pad n) := by
  have h1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = false := by
    rw [Begin.ult64, ofNat_word (by omega), ofNat_word (by decide)]
    exact decide_eq_false (by omega)
  show BinOp.and.apply .W64 (BinOp.add.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 3) (env.vars 24)) (if CmpOp.ult.apply .W64 (env.vars 24) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BitVec.ofNat 64 1152921504606846972) = _
  rw [h, h1, ite_eq_right Bool.false_ne_true, add64, add64, ← BitVec.ofNat_add, ← BitVec.ofNat_add, (pad_le h0).2]
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ &&& BitVec.setWidth 64 _) = _
  simp only [BitVec.setWidth_eq]
  rw [← BitVec.ofNat_and, Nat.add_zero, Nat.add_comm 3 n, and_four (by omega)]

/-- A shift by three. -/
theorem shl3 (n : Nat) : BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * n) := by
  rw [shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The loop's count: the code takes it from the length's last two bits. -/
theorem loop_count {n c : Nat} (h1 : 1 < c) (h3 : c ≤ 3) (hc : n % 4 = 4 - c) (hn : n < 2 ^ 64) :
    BinOp.and.apply .W32 (UnOp.not.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 n))) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c - 1) := by
  have key : ∀ x : BitVec 64, BinOp.and.apply .W32 (UnOp.not.apply .W32 (UnOp.trunc.apply .W32 x)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (3 - x.toNat % 4) := fun x ↦ by
    show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (~~~BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 3)) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ofNat]
    rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hc]
  congr 1
  omega

/-- A word of the constant one. -/
theorem bit_eval [Kraken.Labels] {env : Env} {i : Nat} : ((Sym.lit (if i % 3 = 0 then 1 else 0)).eval env).toNat = if i % 3 = 0 then 1 else 0 := by split <;> rfl

/-- Ranges in ranges. -/
theorem within_trans {L1 L2 L3 : List (Nat × Nat)} (h : within L1 L2 = true) (h' : within L2 L3 = true) : within L1 L3 = true := List.all_eq_true.mpr fun r hr ↦ by
  have h1 := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h1 | ⟨r', hr', h2, h3⟩
  · exact .inl h1
  · have h4 := List.all_eq_true.mp h' r' hr'
    simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true] at h4
    rcases h4 with h4 | ⟨r2, hr2, h5, h6⟩
    · exact .inl (by omega)
    · exact .inr ⟨r2, hr2, by omega, by omega⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps

/-- **The constant one** is in place, none of the stack and of no held block. -/
theorem one_seen (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own m)
    (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])]) :
    Seen S m0 m.dmem ((Kraken.label! oneL).toBitVec, 24) ∧ (∀ i < 3, ByteWord m.dmem ((Kraken.label! oneL).toBitVec + BitVec.ofNat 64 (8 * i)) 8 (lwk i (1 : E))) ∧
      ∀ b ∈ own, ∀ q, InRange (Kraken.label! oneL).toBitVec 24 q → ¬ InRange b.1 b.2 q := by
  have cmem : ((Kraken.label! oneL).toBitVec, 24) ∈ tableRegions [(oneL, wordsLE [1, 0, 0])] := List.mem_singleton_self _
  have cnow := fun q (hq : InRange (Kraken.label! oneL).toBitVec 24 q) ↦ Ro.now H hk ⟨_, cmem, hq⟩
  have ctab := hT _ (List.mem_singleton_self _)
  refine ⟨⟨Nat.zero_lt_succ 23, (Ro.off _ cmem).1, fun i hi ↦ (cnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (cnow q hq).2.2.2.2.2⟩, fun m hm i hi ↦ ?_, fun b hb q hq ↦ ro_own hk Ro hb ⟨_, cmem, hq⟩⟩
  have hlt : 8 * m + i < (wordsLE [1, 0, 0]).length := by show _ < 24; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (cnow _ (inRange_lt' (by omega))).1]
  refine (ctab.1.1 (8 * m + i) hlt).trans ?_
  rw [← List.getElem?_eq_getElem]
  exact one_words m hm i hi

/-- **The missing ones are written** after the `n` stored scalars, in the block `b`. -/
theorem fill (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
    (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])]) {t c : Nat} (ht : t < 3) (h0c : 0 < c) (h3 : c ≤ 3)
    (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hL : within padL L = true) {b : Buf} (hb : (b.ptr, 24 * b.cap) ∈ l1 ++ l2) (hbh : (b.ptr, 24 * b.cap) ∉ hold) {xs : List E} (hcap : xs.length + c ≤ b.cap)
    (hsm : b.cap < 2 ^ 59) (hc4 : 1 < c → xs.length % 4 = 4 - c)
    (hptr : FW m0 st.data 1480 b.ptr.toNat) (hes : EsAt st.data.dmem b.ptr xs) (hax : reg st.data .rax = BitVec.ofNat 64 xs.length) (h12 : reg st.data .r12 = BitVec.ofNat 64 xs.length)
    (hx : reg st.data (new t).rX = BitVec.ofNat 64 c) (hpc : st.pc = Host.addrOf (k + (new t).f)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (new t).j) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → EsAt st'.data.dmem b.ptr (xs ++ List.replicate c 1) →
      reg st'.data (new t).rR = BitVec.ofNat 64 (xs.length + c) → (∀ p ∈ live t, reg st'.data p.1 = reg st.data p.1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc' : (b.ptr, 24 * b.cap) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  let a : BitVec 64 := b.ptr + BitVec.ofNat 64 (24 * xs.length)
  let o : BitVec 64 := (Kraken.label! oneL).toBitVec
  have lb := own_live P.kept hc'
  have na : a.toNat = b.ptr.toNat + 24 * xs.length := toNat_add_ofNat _ _ (by have := lb.2.2.2.2.2; simp only at this; omega)
  have place : ∀ {st : MachineState}, Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → Seen S m0 st.data.dmem (a, 24 * c) ∧ Seen S m0 st.data.dmem (o, 24) ∧ Apart a (24 * c) o 24 ∧
      ∀ i < 3, ByteWord st.data.dmem (o + BitVec.ofNat 64 (8 * i)) 8 (lwk i (1 : E)) := fun {st} P ↦ by
    have s1 : Seen S m0 st.data.dmem (a, 24 * c) := (own_seen H P.kept hc').part (o := 24 * xs.length) (k := 24 * c) (by simp only; omega) (by omega)
    obtain ⟨s2, w2, a2⟩ := one_seen H P.kept Ro hT
    refine ⟨s1, s2, Fragment.apart_of_disjoint (by omega) (by decide) s1.noWrap s2.noWrap fun q h1 h2 ↦ a2 _ hc' q h2 ?_, w2⟩
    have := (inRange_iff s1.noWrap).mp h1
    exact (inRange_iff lb.2.1).mpr (by simp only at this ⊢; omega)
  have inb : ∀ q, InRange a (24 * c) q → InRange b.ptr (24 * b.cap) q := fun q h1 ↦ by
    have := (inRange_iff (place P).1.noWrap).mp h1
    exact (inRange_iff lb.2.1).mpr (by simp only at this ⊢; omega)
  have w0 : ∀ {m : MachineData}, (∀ i < 3, ByteWord m.dmem (o + BitVec.ofNat 64 (8 * i)) 8 (lwk i (1 : E))) → ByteWord m.dmem (o + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 1) ∧ ByteWord m.dmem (o + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 0) :=
    fun h ↦ ⟨(by decide +kernel : lwk 0 (1 : E) = BitVec.ofNat 64 1) ▸ h 0 (by decide), (by decide +kernel : lwk 1 (1 : E) = BitVec.ofNat 64 0) ▸ h 1 (by decide)⟩
  -- the scalars, once the ones are written
  have done : ∀ {st' : MachineState}, (∀ q, ¬ InRange a (24 * c) q → InRange b.ptr (24 * b.cap) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ i < 3 * c, WordAt st'.data.dmem (a + BitVec.ofNat 64 (8 * i)) 8 (if i % 3 = 0 then 1 else 0)) → EsAt st'.data.dmem b.ptr (xs ++ List.replicate c 1) := fun {st'} h1 h2 ↦ by
    refine es_append (Ag.es hes fun i hi ↦ h1 _ (fun hx ↦ ?_) (inRange_lt' (by omega))) (esAt_of_words (by rw [List.length_replicate]; exact (place P).1.noWrap) fun e he m hm ↦ ?_) ?_
    · have h4 := (inRange_iff (place P).1.noWrap).mp hx
      have e : (b.ptr + BitVec.ofNat 64 i).toNat = b.ptr.toNat + i := toNat_add_ofNat _ _ (by have := lb.2.2.2.2.2; simp only at this; omega)
      simp only at h4
      omega
    · rw [List.length_replicate] at he
      have h4 := h2 (3 * e + m) (by omega)
      rw [show 8 * (3 * e + m) = 24 * e + 8 * m by omega] at h4
      have e1 : (List.replicate c (1 : E)).getD e 0 = 1 := by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left he]; rfl
      rw [e1, show (lwk m (1 : E)).toNat = if (3 * e + m) % 3 = 0 then 1 else 0 by
        rw [show (3 * e + m) % 3 = m by omega]; clear * - hm; interval_cases m <;> decide +kernel]
      exact h4
    · rw [List.length_append, List.length_replicate]
      have := lb.2.1
      unfold NoWrap at this ⊢
      simp only at this
      omega
  let vs (i : Nat) : List (BitVec 64) := [a, o, BitVec.ofNat 64 xs.length, if i = 0 then b.ptr else 0]
  have hrs : ∀ i, (atF t c).regions (ghosts m0 (vs i)) = frameReg m0 :: [(a, 24 * c), (o, 24)] := fun i ↦ rfl
  have hrs' : ∀ i, (atFill t c).regions (ghosts m0 (vs i)) = frameReg m0 :: [(a, 24 * c), (o, 24)] := fun i ↦ rfl
  have b1 : ((atF t c).envAt k (ghosts m0 (vs 0)) st.data).base 1 = a := base_at (i := 0) (hrs 0) rfl
  have b2 : ((atF t c).envAt k (ghosts m0 (vs 0)) st.data).base 2 = o := base_at (i := 1) (hrs 0) rfl
  have hal : placeS.eval ((atF t c).envAt k (ghosts m0 (vs 0)) st.data) = a := by
    show BinOp.add.apply .W64 b.ptr (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 xs.length) (BinOp.mul.apply .W64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
    have e : BinOp.add.apply .W64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 (xs.length * 2)) = BitVec.ofNat 64 (3 * xs.length) := by rw [add64, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
    rw [mul64, ← BitVec.ofNat_mul, e, shl3, add64]
    exact congrArg (fun n ↦ b.ptr + BitVec.ofNat 64 n) (by omega)
  have lv : ∀ {st' : MachineState} {A : Cut2} {gh : Nat → BitVec 64} {st1 : MachineState} {l : List (Reg64 × Sym)}, AllOf (fun p ↦ reg st'.data p.1 = p.2.eval (A.envAt k gh st1.data)) l → (∀ p ∈ live t, p ∈ l) →
      ∀ p ∈ live t, reg st'.data p.1 = reg st1.data p.1 := fun {st' A gh st1 l} h h1 p hp' ↦ by
    have h2 := mem_of_allOf h (h1 p hp')
    have h4 : p.2 = .reg p.1 := (by decide : ∀ t < 3, ∀ p ∈ live t, p.2 = .reg p.1) t ht p hp'
    rw [h4] at h2
    exact h2
  have ls := (stays_ok t ht).2.2 c (by omega)
  have hst : ∀ {ws : List Want}, stays padL ws = true → stays L ws = true := fun {ws} h ↦ List.all_eq_true.mpr fun w hw ↦ by
    have := List.all_eq_true.mp h w hw
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    exact this.imp_right fun h ↦ ⟨h.1, within_trans h.2 hL⟩
  refine P.want H (psIn g m0) hp (c := (b.ptr, 24 * b.cap)) (by have := f_ok t ht (c - 1) (by omega); rwa [Nat.sub_add_cancel h0c] at this) (hst ls.1) (hrs 0) (fun r hr ↦ ?_) (List.pairwise_pair.mpr (place P).2.2.1) hpc (fun p hp' ↦ ?_)
    (fun w hw' ↦ ?_) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact b2) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact (hal.trans b1.symm).trans (BitVec.add_zero _).symm) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (.inr ⟨hb, hbh⟩) (fun w hw' p hp' b' n hb' ↦ ?_) hs ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [(place P).1, (place P).2.1]
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H (hrs 0) 0).symm, hax, h12, hx]
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact frame_in H (hrs 0) (.of hptr rfl)
    · rw [b2]; exact (w0 (place P).2.2.2).1
    · rw [b2]; exact (w0 (place P).2.2.2).2
  · have e : p = (1, 0, 24) := by
      unfold wantsF at hw'
      split at hw' <;> · rw [List.mem_singleton.mp hw'] at hp'; first | exact List.mem_singleton.mp hp' | cases hp'
    subst e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a, 24 * c) = some (b', n) from hb'))
    exact inb
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨fun st1 G hs1 hlv ↦ ?_, trivial⟩
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, q1, r1, -, w1⟩ := G.live rfl
    refine cont st1 (G.stop _ rfl) P1 f1 (done (fun q h1 h2 ↦ q1 q (P.kept.own_stk H hc' h2) fun p hp' b' n hb' hx' ↦ ?_) fun i hi ↦ ?_) (r1.1.trans ?_) (lv r1 fun p hp' ↦ .tail _ (List.mem_append_right _ hp')) hs1
    · rw [List.mem_singleton.mp hp'] at hb' hx'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a, 24 * 1) = some (b', n) from hb'))
      exact h1 ((inRange_iff (place P).1.noWrap).mpr (by simp only at hx' ⊢; omega))
    · have := mem_of_allOf w1 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) a (24 * 1) rfl
      rw [bit_eval] at this; exact this
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 1) = _
      rw [add64, ← BitVec.ofNat_add]
  · rw [wantsF, ite_eq_right hc1]
    refine ⟨fun st1 G hs1 hlv ↦ ?_, trivial⟩
    obtain ⟨P1, s1⟩ := hlv rfl
    obtain ⟨-, f1, q1, r1, -, -⟩ := G.live rfl
    have hdx : reg st1.data .rdx = BitVec.ofNat 64 (c - 1) := r1.2.2.1.trans (loop_count (by omega) h3 (hc4 (by omega)) (by omega))
    have c1 : ((atFill t c).envAt k (ghosts m0 (vs 1)) st1.data).base 1 = a := base_at (i := 0) (hrs' 1) rfl
    have c2 : ((atFill t c).envAt k (ghosts m0 (vs 1)) st1.data).base 2 = o := base_at (i := 1) (hrs' 1) rfl
    refine P1.want H (psIn g m0) hp (c := (b.ptr, 24 * b.cap)) (fill_ok t ht c (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) (hst ls.2) (hrs' 1) (fun r hr ↦ ?_) (List.pairwise_pair.mpr (place P1).2.2.1) (G.stop _ rfl) (fun p hp' ↦ ?_)
      (fun w hw' ↦ ?_) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact c2) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (.inr ⟨hb, hbh⟩) (fun w hw' p hp' b' n hb' ↦ ?_) hs1 ⟨fun st2 G2 hs2 hlv2 ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [(place P1).1, (place P1).2.1]
    · simp only [atFill, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H (hrs' 1) 0).symm
      · exact r1.1
      · exact (r1.2.1.trans hal).trans (c1.symm.trans (BitVec.add_zero _).symm)
      · exact hdx
      · exact r1.2.2.2.1
    · simp only [atFill, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · rw [c2]; exact (w0 (place P1).2.2.2).1
      · rw [c2]; exact (w0 (place P1).2.2.2).2
    · rw [List.mem_singleton.mp hw'] at hp'
      rw [List.mem_singleton.mp hp'] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a, 24 * c) = some (b', n) from hb'))
      exact inb
    · obtain ⟨P2, -⟩ := hlv2 rfl
      obtain ⟨-, f2, q2, r2, -, w2⟩ := G2.live rfl
      refine cont st2 (G2.stop _ rfl) P2 (f1.into f2 rfl) (done (fun q h1 h2 ↦ (q2 q (P.kept.own_stk H hc' h2) fun p hp' b' n hb' hx' ↦ ?_).trans (s1 q (P.kept.own_stk H hc' h2) fun h ↦ absurd rfl h)) fun i hi ↦ ?_) (r2.1.trans ?_)
        (fun p hp' ↦ (lv r2 (fun p hp' ↦ .tail _ (List.mem_append_right _ hp')) p hp').trans (lv r1 (fun p hp' ↦ List.mem_append_right _ hp') p hp')) hs2
      · rw [List.mem_singleton.mp hp'] at hb' hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a, 24 * c) = some (b', n) from hb'))
        exact h1 ((inRange_iff (place P).1.noWrap).mpr (by simp only at hx' ⊢; omega))
      · have := mem_of_allOf w2 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) a (24 * c) rfl
        rw [bit_eval] at this; exact this
      · show BinOp.add.apply .W64 (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 xs.length)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1) = _
        rw [add64 (BitVec.ofNat 64 c), ← BitVec.ofNat_add, sub_ofNat (by omega), add64, ← BitVec.ofNat_add]
        exact congrArg _ (by omega)

end

#guard_axioms fill

end ProverAsm.Bus.X64.Products.Two
