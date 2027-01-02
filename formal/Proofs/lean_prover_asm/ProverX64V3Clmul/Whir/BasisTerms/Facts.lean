module

public import ProverX64V3Clmul.Whir.BasisTerms.Contract
public import ProverX64V3Clmul.Whir.BasisTerms.RingChecks
public import ProverX64V3Clmul.Whir.Kernels.Place

/-!
# `Terms::lift`'s blocks: what each cut knows

- `locP`: the place of the locals, from the entry's RSP. `own_loc`: they are the claim's stack.
- `jobN`: the job's data and places with any new elements: the patterns and each ring are stages of this kind (`newAt`, `newXor`). `Xc`: a claim of it, `G`: the job's words, which every cut has. `con_ok`, `words_at`: memory holds them at the trampoline's entry.
- `nums`: the numbers of a block of the claim: each is `1024` elements.
- `Qh`, `Qk`: the ghosts of a block, and of its bounds.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- What a new element's byte is, from memory. -/
abbrev New := DataMem → Nat → Nat → UInt8

/-- The job's data and places with the new elements `N`. -/
abbrev jobN [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) (N : New) : ChunkJob := { basisTermsJob A D nB with new := N }

/-- A claim of it. -/
abbrev Xc [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) (N : New) (c : Claim) (m : MachineData) (S : Nat) : Ctx := ⟨jobN A D nB N, c, m, S⟩

/-- **The job after `i` rings**: the patterns' sums and those of the first `i` rings. The patterns' loop runs the job with `i = 0`, ring `i` adds to it. -/
def newAt (D : Dat) (i : Nat) : New := fun _ j o ↦ (D.pat (j / 1024) (j % 1024) D.tabs.length + D.ring j i).toBytes.getD o 0

/-- What is added to the bytes of element `j`. -/
def newXor [Kraken.Labels] (A : BasisTermsAt) (v : Nat → E) : New := fun d j o ↦
  (d.get? (A.base + BitVec.ofNat 64 (24 * j + o))).getD 0 ^^^ (v j).toBytes.getD o 0

/-- The place of the locals, with the return address of a call. -/
def locP (m : MachineData) : BitVec 64 := rspOf m - 6112#64

/-- **The job's words.** -/
def G [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) (m : MachineData) : Nat → BitVec 64
  | 18 => addrOf ".LCPI668_0"
  | 19 => gotAddr "memset"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 1024
  | 25 => BitVec.ofNat 64 (1024 * nB)
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.tp + BitVec.ofNat 64 56
  | 29 => A.gsv + BitVec.ofNat 64 8
  | 30 => A.npp
  | 31 => A.rv + BitVec.ofNat 64 8
  | 32 => A.blp
  | 33 => A.tp
  | 34 => A.gsv
  | 35 => A.rv
  | 36 => A.pp
  | 37 => BitVec.ofNat 64 D.tabs.length
  | 38 => A.gb
  | 39 => BitVec.ofNat 64 D.gs.length
  | 40 => A.rb
  | 41 => BitVec.ofNat 64 D.rings.length
  | 42 => locP m
  | _ => 0

/-- The place of element `j`. -/
def ent (A : BasisTermsAt) (j : Nat) : BitVec 64 := A.base + BitVec.ofNat 64 (24 * j)

/-- **Block `h`.** -/
def Qh (h : Nat) (g : Nat → BitVec 64) : Prop := g 50 = BitVec.ofNat 64 h ∧ g 51 = BitVec.ofNat 64 (24 * h) ∧ g 52 = 0#64 - BitVec.ofNat 64 (24 * h)

/-- **Its bounds.** -/
def Qk (A : BasisTermsAt) (h : Nat) (g : Nat → BitVec 64) : Prop := Qh h g ∧ g 43 = BitVec.ofNat 64 1024 ∧ g 53 = ent A (1024 * h)

end

public section

variable [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {nB : Nat} {N N' : New} {c : Claim} {m : MachineData} {S B : Nat} {g : Nat → BitVec 64}

/-! ## The same claim with other new elements -/

theorem inv_to {d : DataMem} (h : (jobN A D nB N).ChunkInv d) : (jobN A D nB N').ChunkInv d :=
  ⟨h.data, h.cl, h.view, h.base, h.widthAt, h.len, h.width, h.noWrap, h.mapped, h.fits, h.apart, h.src⟩

theorem newAt_ok (i : Nat) : (jobN A D nB (newAt D i)).Ok := ⟨show 0 < 24 by decide, fun _ _ _ _ _ _ _ _ ↦ rfl, (basisTerms_ok A D nB).src⟩

theorem newXor_ok (v : Nat → E) : (jobN A D nB (newXor A v)).Ok :=
  ⟨show 0 < 24 by decide, fun _ _ _ _ _ h o ho ↦ congrArg (fun z : Option UInt8 ↦ z.getD 0 ^^^ (v _).toBytes.getD o 0) (h o ho), (basisTerms_ok A D nB).src⟩

theorem ok_to {F : Nat} (h : Ok F (Xc A D nB N c m S)) (ok : (jobN A D nB N').Ok) : Ok F (Xc A D nB N' c m S) :=
  ⟨h.st, h.le, h.rdi, h.rsi, h.rdx, h.stk, h.room, h.rule, h.off, inv_to h.inv, ok, fun d hd q hq ↦ h.mapped d (inv_to hd) q hq⟩

/-- **After all the rings the elements are the job's.** -/
theorem newAt_all : newAt D D.rings.length = (basisTermsJob A D nB).new := rfl

/-! ## The places on the stack -/

/-- **Where the code's stack is**: the locals below the pushes, and room for the runtime below. -/
theorem place (h : Ok L.F (Xc A D nB N c m S)) (hS : frame + B ≤ S) :
    (rspOf m).toNat - S + B ≤ (locP m).toNat ∧ (locP m).toNat + 6112 = (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := h.rsp
  simp only at h1
  unfold frame at hS
  have e : (locP m).toNat = (rspOf m).toNat - 6112 := by rw [locP]; exact toNat_sub (n := 6112) (by omega)
  omega

/-- Bytes below the pushes are the claim's stack. -/
theorem stReg {b : BitVec 64} {n : Nat} (hN : 0 < n) (h1 : (rspOf m).toNat - S ≤ b.toNat) (h2 : b.toNat + n + 48 ≤ (rspOf m).toNat) :
    StReg L.F (Xc A D nB N c m S) b n := by
  have h3 := (rspOf m).isLt
  have hw : NoWrap b n := by unfold NoWrap; omega
  refine ⟨hw, hN, fun i hi ↦ ?_⟩
  rw [toNat_off hw hi]
  show (rspOf m).toNat - S ≤ _ ∧ _ + 48 < (rspOf m).toNat
  omega

/-- `n ≤ 6064` bytes from the locals' place on. -/
theorem own_all (h : Ok L.F (Xc A D nB N c m S)) (hS : frame + B ≤ S) {j n : Nat} (hN : 0 < n) (hN' : n ≤ 6064) (hj : g j = locP m) :
    StOwn L.F (Xc A D nB N c m S) [(j, n)] g := by
  obtain ⟨p1, p2, -⟩ := place h hS
  refine ⟨fun p hp ↦ ?_, by simp⟩
  obtain rfl : p = (j, n) := List.mem_singleton.mp hp
  simp only [hj]
  exact stReg hN (by omega) (by omega)

theorem own_loc (h : Ok L.F (Xc A D nB N c m S)) (hS : frame + B ≤ S) (h42 : g 42 = locP m) : StOwn L.F (Xc A D nB N c m S) loc g :=
  own_all h hS (by decide) (by decide) h42

/-! ## A block -/

/-- **The numbers of block `h` of the claim.** -/
theorem nums (ok : Ok L.F (Xc A D nB N c m S)) {h : Nat} (hh : h < c.stop) :
    h < nB ∧ (basisTermsJob A D nB).lo h = 1024 * h ∧ (basisTermsJob A D nB).lo (h + 1) = 1024 * h + 1024 ∧ A.base.toNat + 24 * (1024 * nB) < 2 ^ 64 := by
  have hle := ok.le
  obtain ⟨a1, a2, a3, -⟩ := lo_facts (J := basisTermsJob A D nB) (t := h) (show 0 < 1024 by decide) (Nat.lt_of_lt_of_le hh hle)
  have a1 : 1024 * h < 1024 * nB := a1
  have a3 : (basisTermsJob A D nB).lo (h + 1) = 1024 * h + min (1024 * nB - 1024 * h) 1024 := a3
  exact ⟨by omega, a2, by rw [a3]; omega, ok.inv.fits⟩

/-! ## The job's words -/

/-- The words at an address. -/
theorem obj (h : Ok L.F (Xc A D nB N c m S)) {o : BitVec 64 × List Nat} (ho : o ∈ objs A D) : NoWrap o.1 (8 * o.2.length) ∧
    ∀ i < o.2.length, WordAt m.dmem (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0) := h.inv.src.1 o ho

theorem obj_reg (h : Ok L.F (Xc A D nB N c m S)) {o : BitVec 64 × List Nat} (ho : o ∈ objs A D) (hl : 0 < o.2.length) :
    RdReg (Xc A D nB N c m S) o.1 (8 * o.2.length) := whole (obj h ho).1 (by omega) fun _ hp ↦ .inr (.inl ⟨o, ho, hp⟩)

/-- The bytes at an address. -/
theorem blk (h : Ok L.F (Xc A D nB N c m S)) {b : BitVec 64 × List UInt8} (hb : b ∈ blks A D) : NoWrap b.1 b.2.length ∧ BytesAt m.dmem b.1 b.2 := h.inv.src.2.1 b hb

theorem blk_reg (h : Ok L.F (Xc A D nB N c m S)) {b : BitVec 64 × List UInt8} (hb : b ∈ blks A D) {o n : Nat} (ho : o + n ≤ b.2.length) (hn : 0 < n) :
    RdReg (Xc A D nB N c m S) (b.1 + BitVec.ofNat 64 o) n := rdReg_sub (blk h hb).1 ho hn fun _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)

/-- **The closure's chain**: the first eight objects. -/
theorem mem_head (i : Nat) (hi : i < 8) : ([(A.cl, [A.u.toNat]), (A.u, [A.tp.toNat, A.gsv.toNat, A.npp.toNat, A.rv.toNat, A.blp.toNat]),
    (A.tp + BitVec.ofNat 64 56, [A.pp.toNat, D.tabs.length]), (A.gsv + BitVec.ofNat 64 8, [A.gb.toNat, D.gs.length]), (A.npp, [D.tabs.length]),
    (A.rv + BitVec.ofNat 64 8, [A.rb.toNat, D.rings.length]), (A.blp, [1024]), (gotAddr "memset", [(Kraken.label! "memset").toBitVec.toNat])] :
      List (BitVec 64 × List Nat))[i]'hi ∈ objs A D := List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi))

theorem mem_tab : ((addrOf ".LCPI668_0", shuffle ++ shuffle) : BitVec 64 × List UInt8) ∈ blks A D :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))

/-- **The regions of every cut are bytes that the claim reads.** -/
theorem con_ok (h : Ok L.F (Xc A D nB N c m S)) : ConOk (Xc A D nB N c m S) L (G A D nB m) := by
  obtain ⟨w1, w2, w3⟩ := h.inv.noWrap
  intro p hp
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  · exact whole w1 (by decide) fun _ hp ↦ .inl (.inl hp)
  · exact whole w2 (by decide) fun _ hp ↦ .inl (.inr (.inl hp))
  · exact whole w3 (by decide) fun _ hp ↦ .inl (.inr (.inr hp))
  · exact obj_reg h (mem_head 0 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 1 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 2 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 3 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 4 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 5 (by decide)) (Nat.zero_lt_succ _)
  · exact obj_reg h (mem_head 6 (by decide)) (Nat.zero_lt_succ _)
  · exact whole (blk h mem_tab).1 (by decide) fun _ hp ↦ .inr (.inr ⟨_, mem_tab, hp⟩)
  · exact obj_reg h (mem_head 7 (by decide)) (Nat.zero_lt_succ _)

/-- **Memory holds the job's words at the entry.** -/
theorem words_at (h : Ok L.F (Xc A D nB N c m S)) {env : Env} (hb : ∀ j < 13, env.base j = ([g0 (Xc A D nB N c m S) L.F (G A D nB m) 17, A.data, A.e, A.v, A.cl, A.u,
      A.tp + BitVec.ofNat 64 56, A.gsv + BitVec.ofNat 64 8, A.npp, A.rv + BitVec.ofNat 64 8, A.blp, addrOf ".LCPI668_0", gotAddr "memset"] : List (BitVec 64)).getD j 0)
    (hv : ∀ j, 18 ≤ j → j < 43 → env.vars j = G A D nB m j) :
    ∀ w ∈ L.words, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  have i1 := h.inv.data
  have i2 := h.inv.cl
  have i3 := h.inv.view
  have i4 := h.inv.base
  have i5 : WordAt m.dmem (A.v + 8#64) 8 1024 := h.inv.widthAt
  have i6 := h.inv.len
  have W : ∀ {j off v : Nat} {a : BitVec 64} {s : Sym}, env.base j = a → WordAt m.dmem (a + BitVec.ofNat 64 off) 8 v → (s.eval env).toNat = v → ∀ i < 8,
      m.dmem.get? (env.base j + BitVec.ofNat 64 (off + i)) = some (byteOf (s.eval env) i) := fun {j off v a s} ha hw hs i hi ↦ by
    rw [ha, ← add_ofNat_add]; exact byte_of_word hw hs hi
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have P : ∀ j : Nat, (Sym.eval env (.ptr j 0)) = env.base j := fun j ↦ BitVec.add_zero _
  have V : ∀ j, 18 ≤ j → j < 43 → Sym.eval env (.var j) = G A D nB m j := hv
  have lt : ∀ {a : BitVec 64} {v : Nat}, WordAt m.dmem a 8 v → (BitVec.ofNat 64 v).toNat = v := fun {a v} hv ↦ toNat_ofNat_of (LibcWitness.WordAt.lt64 hv)
  have o1 := (obj h (mem_head 0 (by decide))).2
  have o2 := (obj h (mem_head 1 (by decide))).2
  have o3 := (obj h (mem_head 2 (by decide))).2
  have o4 := (obj h (mem_head 3 (by decide))).2
  have o5 := (obj h (mem_head 4 (by decide))).2
  have o6 := (obj h (mem_head 5 (by decide))).2
  have o7 := (obj h (mem_head 6 (by decide))).2
  have o8 := (obj h (mem_head 7 (by decide))).2
  have tb : BytesAt m.dmem (addrOf ".LCPI668_0") (shuffle ++ shuffle) := (blk h mem_tab).2
  intro w' hw
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W (hb 1 (by decide)) (by rw [z]; exact i1) (by rw [P, hb 2 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) (by rw [z]; exact i2) (by rw [P, hb 4 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) i3 (by rw [P, hb 3 (by decide)]; rfl)
  · exact W (hb 3 (by decide)) (by rw [z]; exact i4) (by rw [V 23 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i5 (by rw [V 24 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i6 (by rw [V 25 (by decide) (by decide)]; exact lt i6)
  · exact W (hb 4 (by decide)) (o1 0 (Nat.le_of_ble_eq_true rfl)) (by rw [P, hb 5 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (o2 0 (Nat.le_of_ble_eq_true rfl)) (by rw [V 33 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (o2 1 (Nat.le_of_ble_eq_true rfl)) (by rw [V 34 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (o2 2 (Nat.le_of_ble_eq_true rfl)) (by rw [P, hb 8 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (o2 3 (Nat.le_of_ble_eq_true rfl)) (by rw [V 35 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (o2 4 (Nat.le_of_ble_eq_true rfl)) (by rw [P, hb 10 (by decide)]; rfl)
  · exact W (hb 6 (by decide)) (o3 0 (Nat.le_of_ble_eq_true rfl)) (by rw [V 36 (by decide) (by decide)]; rfl)
  · exact W (hb 6 (by decide)) (o3 1 (Nat.le_of_ble_eq_true rfl)) (by rw [V 37 (by decide) (by decide)]; exact lt (o3 1 (Nat.le_of_ble_eq_true rfl)))
  · exact W (hb 7 (by decide)) (o4 0 (Nat.le_of_ble_eq_true rfl)) (by rw [V 38 (by decide) (by decide)]; rfl)
  · exact W (hb 7 (by decide)) (o4 1 (Nat.le_of_ble_eq_true rfl)) (by rw [V 39 (by decide) (by decide)]; exact lt (o4 1 (Nat.le_of_ble_eq_true rfl)))
  · exact W (hb 8 (by decide)) (o5 0 (Nat.le_of_ble_eq_true rfl)) (by rw [V 37 (by decide) (by decide)]; exact lt (o5 0 (Nat.le_of_ble_eq_true rfl)))
  · exact W (hb 9 (by decide)) (o6 0 (Nat.le_of_ble_eq_true rfl)) (by rw [V 40 (by decide) (by decide)]; rfl)
  · exact W (hb 9 (by decide)) (o6 1 (Nat.le_of_ble_eq_true rfl)) (by rw [V 41 (by decide) (by decide)]; exact lt (o6 1 (Nat.le_of_ble_eq_true rfl)))
  · exact W (hb 10 (by decide)) (o7 0 (Nat.le_of_ble_eq_true rfl)) rfl
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 0) tb (by decide) hi
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 8) tb (by decide) hi
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 16) tb (by decide) hi
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 24) tb (by decide) hi
  · exact W (hb 12 (by decide)) (o8 0 (Nat.le_of_ble_eq_true rfl)) rfl

end

end ProverX64V3Clmul.Whir.BasisTerms
