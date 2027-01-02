import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubClaims
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Slots
import ProverAsm.Heavy

/-!
# The public input's claims after the others, and all offsets

`all_slots`: 6204 to 6297. The three claims are copied behind the others, whose `Vec` has the room; then each claim's column becomes its offset, and the `Vec` at 296 is the result.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverAsm.Contract.Bus.Balance
open ProverAsm.Statement.Bus (EsAt VecEAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear)
open ProverAsm.Bus.X64.ProductsInto (limbW)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

theorem shr3_nat {x : Nat} (h : x < 2 ^ 64) : BinOp.shr.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x / 8) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ >>> shiftCount .W64 (BitVec.ofNat 64 3)) = _
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide +kernel]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.setWidth_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem sub_ptr (a b : BitVec 64) : BinOp.sub.apply .W64 (a + b) a = b := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ - BitVec.setWidth 64 _) = _
  simp only [BitVec.setWidth_eq]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- **The number of the claims**, from the bytes between the start and the end. -/
theorem num_eval [Kraken.Labels] {E : Env} {cb : BitVec 64} {n : Nat} (h1 : (Sym.var 22).eval E = cb + BitVec.ofNat 64 (56 * n)) (h2 : (Sym.var 21).eval E = cb) (hn : n < 2 ^ 32) : numC.eval E = BitVec.ofNat 64 n := by
  show BinOp.mul.apply .W64 (BitVec.ofNat 64 7905747460161236407) (BinOp.shr.apply .W64 (BinOp.sub.apply .W64 ((Sym.var 22).eval E) ((Sym.var 21).eval E)) (BitVec.ofNat 64 3)) = _
  rw [h1, h2, sub_ptr, shr3_nat (by omega), mul_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 56 * n / 8 = 7 * n by omega]
  omega

/-- **A claim from its seven words.** -/
theorem seven_item {d : DataMem} {own : List (BitVec 64 × Nat)} {a q : BitVec 64} {n c : Nat} {v : E} {pt : List E} (W : ∀ i < 7, ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 ((sevenWords n q c v).getD i 0).toNat) (hl : pt.length = n) (hn : n < 2 ^ 32) (hc : c < 2 ^ 32)
    (hq : q ≠ 0 ∧ q.toNat % 8 = 0) (he : EsAt d q pt) (hh : Held own q (24 * n)) : ColumnClaimAt d a ⟨c, pt, v⟩ ∧ VecHeld own d a pt := by
  have tn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tc : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w0 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 n).toNat := W 0 (by decide)
  have w2 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 n).toNat := W 2 (by decide)
  have w3 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 24) 8 (BitVec.ofNat 64 c).toNat := W 3 (by decide)
  rw [BitVec.add_zero, tn, ← hl] at w0
  rw [tn, ← hl] at w2
  rw [tc] at w3
  refine item_words w0 (W 1 (by decide)) w2 w3 (bytes_limbs fun j ↦ ?_) (by omega) hq (by omega) he (by rw [hl]; exact hh)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  match j with
  | 0 => exact W 4 (by decide)
  | 1 => exact W 5 (by decide)
  | 2 => exact W 6 (by decide)

theorem PlaceAt.same {d d' : DataMem} {kp : List (BitVec 64 × Nat)} {pl : BitVec 64} {zp c x : Nat} (h : PlaceAt d pl c x) (o : OwnSame kp d d') (hpm : (pl, zp) ∈ kp) (hz : 24 * 210 ≤ zp) (hc : c < 210) : PlaceAt d' pl c x := by
  refine ⟨h.1.of_agree fun b hb ↦ ?_, h.2.of_agree fun b hb ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact o _ hpm _ (inRange_lt' (by simp only; omega))
  · rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact o _ hpm _ (inRange_lt' (by simp only; omega))

/-- The three claims. -/
abbrev pubThree (pt : List E) (va vb : E) : List ColumnClaim := [⟨0, pt, va⟩, ⟨1, pt, vb⟩, ⟨2, pt, 0⟩]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own kp : List (BitVec 64 × Nat)} {k n zp qi cap : Nat} {s0 st : MachineState} {R : MachineState → Prop} {cb pl q0 q1 q2 bp : BitVec 64} {cs : List ColumnClaim} {F : ColumnClaim → Nat} {pt : List E} {va vb : E}

/-- **The three claims after the others, then every claim's offset.** -/
theorem all_slots (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (hpc : st.pc = Host.addrOf (k + 6204)) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hre : Reaches s0 st) (hk : ∀ c ∈ kp, c ∈ own) (hcb : (cb, 56 * cap) ∈ own) (hnk : (cb, 56 * cap) ∉ kp)
    (hpm : (pl, zp) ∈ kp) (hzp : 24 * 210 ≤ zp) (r14 : reg st.data .r14 = pl) (r15 : reg st.data .r15 = BitVec.ofNat 64 ncol) (C : ClaimsIn kp st.data.dmem (fr m0 240) cb cap cs) (hcap : cs.length + 3 ≤ cap) (hN : cs.length + 3 < 2 ^ 32) (w72 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 72) 8 bp.toNat)
    (W3 : FrWords m0 st.data.dmem 1344 (threeWords n q0 q1 q2 va vb)) (hl : pt.length = n) (hn : n < 2 ^ 32) (hq : ∀ q ∈ [q0, q1, q2], EsAt st.data.dmem q pt ∧ q ≠ 0 ∧ q.toNat % 8 = 0) (hh : ∀ q ∈ [q0, q1, q2], (q, 24 * n) ∈ kp) (hqi : PlaceAt st.data.dmem pl 5 qi) (ok : ∀ c ∈ cs ++ pubThree pt va vb, SlotOk st.data.dmem pl qi F c)
    (cont : ∀ s, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 ((296, 320) :: pubL) st.data.dmem 6297 own kp σ' s → SlotItems kp s.data.dmem cb (cs ++ pubThree pt va vb) F (cs.length + 3) → reg s.data .rbp = bp → ProverAsm.Runtime.WordAt s.data.dmem (fr m0 296) 8 cap → ProverAsm.Runtime.WordAt s.data.dmem (fr m0 304) 8 cb.toNat →
      ProverAsm.Runtime.WordAt s.data.dmem (fr m0 312) 8 (cs.length + 3) → Eventually (step1 Host.exe) R s) : Eventually (step1 Host.exe) R st := by
  have hc64 : cap < 2 ^ 64 := C.capW.1
  have tcap : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have tlen : (BitVec.ofNat 64 cs.length).toNat = cs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w240 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 240) 8 (BitVec.ofNat 64 cap).toNat := by rw [tcap]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt C.capW
  have w248 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 248) 8 cb.toNat := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt C.buf
    rwa [show off (fr m0 240) 8 = fr m0 248 from (fr_add m0 240 8).symm] at this
  have w256 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 256) 8 (BitVec.ofNat 64 cs.length).toNat := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt C.len
    rw [tlen]
    rwa [show off (fr m0 240) 16 = fr m0 256 from (fr_add m0 240 16).symm] at this
  -- the room is there
  refine go H hpl K okMv ([0, 0, BitVec.ofNat 64 cap, BitVec.ofNat 64 cs.length, pl, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ threeWords n q0 q1 q2 va vb) 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre ⟨r14, r15, trivial⟩
    ⟨W3 0 (by show 0 < 21; decide), W3 1 (by show 1 < 21; decide), W3 2 (by show 2 < 21; decide), W3 3 (by show 3 < 21; decide), W3 4 (by show 4 < 21; decide), W3 5 (by show 5 < 21; decide), W3 6 (by show 6 < 21; decide), W3 7 (by show 7 < 21; decide), W3 8 (by show 8 < 21; decide), W3 9 (by show 9 < 21; decide), W3 10 (by show 10 < 21; decide), W3 11 (by show 11 < 21; decide), W3 12 (by show 12 < 21; decide), W3 13 (by show 13 < 21; decide), W3 14 (by show 14 < 21; decide), W3 15 (by show 15 < 21; decide), W3 16 (by show 16 < 21; decide), W3 17 (by show 17 < 21; decide), W3 18 (by show 18 < 21; decide), W3 19 (by show 19 < 21; decide), W3 20 (by show 20 < 21; decide), w240, w256, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · have := (ule_nat (x := cap - cs.length) (y := 2) G1.conds.1 (sub_nat (by omega) hc64) rfl (by omega) (by decide)).mp rfl
    omega
  obtain ⟨a1, a2, a3, a4, -⟩ := G1.regs
  have f1 : FrSame m0 [(480, 664)] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  have o1 : OwnSame own st.data.dmem s1.data.dmem := Got.held H K G1 rfl
  have V3 : FrWords m0 s1.data.dmem 1344 (threeWords n q0 q1 q2 va vb) := fun i hi ↦ f1.word (by
    have hi : i < 21 := hi
    have : ∀ i < 21, clear [(480, 664)] (1344 + 8 * i) 8 = true := by decide
    exact this i hi) (by have hi : i < 21 := hi; omega) (W3 i hi)
  obtain ⟨-, hw, -, -, -, hw2⟩ := own_live K1 hcb
  have hw2 : cb.toNat + 56 * cap < 2 ^ 64 := hw2
  obtain ⟨sw, sin⟩ := inRange_part (o := 56 * cs.length) (n := 168) hw (by simp only; omega) (by decide)
  have sw : NoWrap (cb + BitVec.ofNat 64 (56 * cs.length)) 168 := sw
  have W3 := V3
  refine go H hpl K1 okApp ([cb + BitVec.ofNat 64 (56 * cs.length), 0, BitVec.ofNat 64 cap, BitVec.ofNat 64 cs.length, pl, cb, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ threeWords n q0 q1 q2 va vb) 168 rfl rfl G1.pc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K1 hcb).part (o := 56 * cs.length) (k := 168) (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, le_rfl, fun x hx ↦ ⟨_, hcb, sin x hx⟩⟩) G1.reach ⟨a1, a2, a3, a4, trivial⟩
    ⟨W3 0 (by show 0 < 21; decide), W3 1 (by show 1 < 21; decide), W3 2 (by show 2 < 21; decide), W3 3 (by show 3 < 21; decide), W3 4 (by show 4 < 21; decide), W3 5 (by show 5 < 21; decide), W3 6 (by show 6 < 21; decide), W3 7 (by show 7 < 21; decide), W3 8 (by show 8 < 21; decide), W3 9 (by show 9 < 21; decide), W3 10 (by show 10 < 21; decide), W3 11 (by show 11 < 21; decide), W3 12 (by show 12 < 21; decide), W3 13 (by show 13 < 21; decide), W3 14 (by show 14 < 21; decide), W3 15 (by show 15 < 21; decide), W3 16 (by show 16 < 21; decide), W3 17 (by show 17 < 21; decide), W3 18 (by show 18 < 21; decide), W3 19 (by show 19 < 21; decide), W3 20 (by show 20 < 21; decide), f1.word rfl (by decide) w248, trivial⟩ rfl trivial ⟨(ad_eval _ _ _).trans ((congrArg (cb + ·) ((ml_nat rfl).trans (by rw [Nat.mul_comm]))).trans (BitVec.add_zero _).symm), trivial⟩ trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, fun s2 G2 K2 ↦ ?_, trivial⟩
  · have := (isE_nat (x := cs.length) (y := 18446744073709551613) G2.conds.1 rfl rfl (by omega) (by decide)).mp rfl
    omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := G2.regs
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, -⟩ := G2.words
  have offs : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (cb + BitVec.ofNat 64 (56 * cs.length)) 168 x → s2.data.dmem.get? x = s1.data.dmem.get? x := fun x hx hn ↦ G2.off x hx fun p hp h1 b n' hbn hin ↦ by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd h1 (by decide)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
    exact hn ((inRange_iff sw).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
  have o2 : OwnSame kp s1.data.dmem s2.data.dmem := fun x hx y hy ↦ offs y (K1.own_stk H (hk x hx) hy) fun hz ↦ hnk (own_eq K1 (hk x hx) hcb hy (sin y hz) ▸ hx)
  have o12 : OwnSame kp st.data.dmem s2.data.dmem := (o1.sub hk).trans o2
  have f2 : FrSame m0 pubL st.data.dmem s2.data.dmem := frSame_add (f1.mono rfl) G2.frame rfl
  have hlen : (cs ++ pubThree pt va vb).length = cs.length + 3 := by rw [List.length_append]; rfl
  have U : ∀ i < 21, ProverAsm.Runtime.WordAt s2.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 (8 * i)) 8 ((threeWords n q0 q1 q2 va vb).getD i 0).toNat := fun i hi ↦ by
    interval_cases i
    exacts [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20]
  have add : ∀ a b, cb + BitVec.ofNat 64 a + BitVec.ofNat 64 b = cb + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have three : ∀ j (hj : j < 3), ColumnClaimAt s2.data.dmem (cb + BitVec.ofNat 64 (56 * (cs.length + j))) ((pubThree pt va vb)[j]'hj) ∧ VecHeld kp s2.data.dmem (cb + BitVec.ofNat 64 (56 * (cs.length + j))) ((pubThree pt va vb)[j]'hj).point := fun j hj ↦ by
    have U' : ∀ i < 7, ProverAsm.Runtime.WordAt s2.data.dmem (cb + BitVec.ofNat 64 (56 * (cs.length + j)) + BitVec.ofNat 64 (8 * i)) 8 ((threeWords n q0 q1 q2 va vb).getD (7 * j + i) 0).toNat := fun i hi ↦ by
      have := U (7 * j + i) (by omega)
      rw [add] at this ⊢
      rwa [show 56 * (cs.length + j) + 8 * i = 56 * cs.length + 8 * (7 * j + i) by omega]
    have es : ∀ q ∈ [q0, q1, q2], EsAt s2.data.dmem q pt := fun q hm ↦ esAt_same o12 (hh q hm) (by rw [hl]) (hq q hm).1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact seven_item (q := q0) (fun i hi ↦ by have := U' i hi; interval_cases i <;> exact this) hl hn (by decide) (hq q0 (by simp)).2 (es q0 (by simp)) (.inr ⟨_, hh q0 (by simp), rfl, le_rfl⟩)
    · exact seven_item (q := q1) (fun i hi ↦ by have := U' i hi; interval_cases i <;> exact this) hl hn (by decide) (hq q1 (by simp)).2 (es q1 (by simp)) (.inr ⟨_, hh q1 (by simp), rfl, le_rfl⟩)
    · exact seven_item (q := q2) (fun i hi ↦ by have := U' i hi; interval_cases i <;> exact this) hl hn (by decide) (hq q2 (by simp)).2 (es q2 (by simp)) (.inr ⟨_, hh q2 (by simp), rfl, le_rfl⟩)
  have items : SlotItems kp s2.data.dmem cb (cs ++ pubThree pt va vb) F 0 := fun j hj ↦ by
    rw [ite_eq_right (Nat.not_lt_zero _)]
    by_cases h1 : j < cs.length
    · rw [List.getElem_append_left h1]
      refine item_move (C.items j h1) (fun _ h ↦ h) o12 fun b hb ↦ ?_
      rw [add]
      refine (offs (cb + BitVec.ofNat 64 (56 * j + b)) (K1.own_stk H hcb (inRange_lt' (by simp only; omega))) fun hx ↦ ?_).trans (o1 _ hcb _ (inRange_lt' (by simp only; omega)))
      have := (inRange_iff sw).mp hx
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · have h3 : j - cs.length < 3 := by rw [hlen] at hj; omega
      have := three (j - cs.length) h3
      rw [List.getElem_append_right (by omega)]
      rwa [show cs.length + (j - cs.length) = j by omega] at this
  have e1 : ∀ {x : BitVec 64}, x = cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 168 → x = cb + BitVec.ofNat 64 (56 * (cs.length + 3)) := fun h ↦ by rw [h, add, ← Nat.mul_add 56 cs.length 3]
  have emul : ∀ {E : Env}, (Sym.var 21).eval E = BitVec.ofNat 64 cs.length → (ml (.var 21) 56).eval E = BitVec.ofNat 64 (56 * cs.length) := fun h ↦ (ml_nat h).trans (by rw [Nat.mul_comm])
  have mvS : ∀ {c x}, c < 210 → PlaceAt st.data.dmem pl c x → PlaceAt s2.data.dmem pl c x := fun hc h ↦ h.same o12 hpm hzp hc
  refine slot_loop H hk hcb hnk (by rw [hlen]; omega) hpl hpm hzp (by rw [hlen]; omega) (by rw [hlen]; exact hN) (d0 := s2.data.dmem) (cap := BitVec.ofNat 64 cap) (e := cb + BitVec.ofNat 64 (56 * (cs.length + 3))) (pl := pl) (s0 := s0) (mvS (by decide) hqi)
    (fun c hc ↦ by obtain ⟨h1, h2, h3, h4⟩ := ok c hc; exact ⟨h1, h2, h3, h4.imp_right fun h ↦ ⟨h.1, mvS h3 h.2⟩⟩) (fun s3 h3 it c1 c2 c3 ↦ ?_) (cs.length + 2) 0 (by rw [hlen]; omega) s2
    ⟨⟨G2.pc, K2, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, G2.reach⟩, items, b3, b5, e1 (b6.trans ((ad_eval _ _ _).trans (congrArg (· + _) ((ad_eval _ _ _).trans (congrArg (cb + ·) (emul rfl)))))), b2, ?_, b1, b4.trans (BitVec.add_zero _).symm⟩
  swap
  · refine b7.trans ((ad_nat (x := 168) rfl (emul rfl)).trans ?_)
    rw [hlen]
    congr 1
    omega
  have f3 : FrSame m0 pubL st.data.dmem s3.data.dmem := frSame_add f2 h3.frame rfl
  rw [hlen] at it
  refine go H hpl h3.kept okCount [0, 0, BitVec.ofNat 64 cap, cb, cb + BitVec.ofNat 64 (56 * (cs.length + 3)), bp] 0 rfl rfl h3.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h3.reach ⟨c1, c2, c3, trivial⟩ ⟨f3.word rfl (by decide) w72, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl
    ⟨fun s4 G4 K4 ↦ ?_, trivial⟩
  have o4 : OwnSame own s3.data.dmem s4.data.dmem := Got.held H h3.kept G4 rfl
  obtain ⟨z1, z2, z3, -⟩ := G4.words
  rw [num_eval (n := cs.length + 3) rfl rfl hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at z3
  refine cont s4 ⟨G4.pc, K4, frSame_add (f3.mono rfl) G4.frame rfl, (o12.trans h3.same).trans (o4.sub hk), G4.reach⟩ (fun j hj ↦ ?_) G4.regs.1 (by rw [← tcap]; exact z1) z2 z3
  have hp : (if j < cs.length + 3 then { (cs ++ pubThree pt va vb)[j] with column := F (cs ++ pubThree pt va vb)[j] } else (cs ++ pubThree pt va vb)[j]).point = (cs ++ pubThree pt va vb)[j].point := by split_ifs <;> rfl
  have := item_move (b := cb + BitVec.ofNat 64 (56 * j)) (by rw [hp]; exact it j hj) (fun _ h ↦ h) (o4.sub hk) fun b hb ↦ by rw [add]; exact o4 _ hcb _ (inRange_lt' (by simp only; rw [hlen] at hj; omega))
  rwa [hp] at this

end

#guard_axioms all_slots

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
