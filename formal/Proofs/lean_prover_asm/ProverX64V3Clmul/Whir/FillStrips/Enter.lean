module

public import ProverX64V3Clmul.Whir.FillStrips.Base

/-!
# The sparse transform's first pass: from the entry to the first window

- `atP`: the walk from the entry to the cut `cP`, after the prologue; `atA`: the call of `malloc` for `data`, to the cut `cA`, or a refused allocation.
- `toH`: the loops that first write `data`, to the cut `cH` at the first window. What they write does not matter: each window writes zeros itself.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off sub64 and64 add64 ev_ptr ev_eq ofNat_inj gOf_none wordAt_of words_ok)
open ProverX64V3Clmul.Whir.RunReplica (reg_of reg_sub noOwn sCut and_32 tab32_words)
open LeanVM.Protocol.KeccakHash (wordBytes)

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool}

/-- **The padding of the frame**, from the caller's RSP. -/
@[expose] def padR (m : MachineData) : Bool := (rspOf m).toNat % 32 != 24

/-- RSP rounded down to a multiple of `32`: the frame's bytes below the saved registers, without the padding. -/
theorem round32 {x : BitVec 64} {p : Nat} (hp : p < 32) (hb : (x.toNat + 1064) % 32 = 0) (hN : x.toNat + 1064 + p < 2 ^ 64) :
    (x + BitVec.ofNat 64 (1064 + p)) &&& BitVec.ofNat 64 (2 ^ 64 - 32) = x + BitVec.ofNat 64 1064 := by
  have e1 : (x + BitVec.ofNat 64 (1064 + p)).toNat = x.toNat + 1064 + p := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (x + BitVec.ofNat 64 1064).toNat = x.toNat + 1064 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [and_32, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e1, e2, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- **The frame's base**, by the caller's RSP: `8` below a multiple of `32`. -/
theorem base32 [Kraken.Labels] (h : Clm A D c m S) (hb : padR m = b) {x : Fx} (hok : Ok (L (pd b)).F x) (hx : rspOf x.m0 = rspOf m) {g : Nat → BitVec 64}
    (hf : Fixed x.m0 (L (pd b)).F g) : ((g 17).toNat + 1064) % 32 = 0 ∧ (g 17).toNat + 1120 + pd b ≤ 2 ^ 64 ∧ pd b < 32 := by
  have h1 := hok.fb hf
  have h2 := hok.rsp
  have h3 := h.h16
  rw [hx] at h1 h2
  have hF : (L (pd b)).F = 1112 + pd b := rfl
  subst hb
  by_cases hc : (rspOf m).toNat % 32 = 24
  · have e : pd (padR m) = 8 := by simp [pd, padR, hc]
    rw [e] at hF h1 ⊢; omega
  · have e : pd (padR m) = 24 := by simp [pd, padR, hc]
    rw [e] at hF h1 ⊢; omega

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- What memory holds at the entry, as the cuts have it. -/
theorem lanes_word {d : DataMem} (h : BytesAt d (addrOf ".LCPI688_0") lanes) {j : Nat} (hj : j < 4) : WordAt d (addrOf ".LCPI688_0" + BitVec.ofNat 64 (8 * j)) 8 j := by
  have h1 : WordAt d (addrOf ".LCPI688_0" + BitVec.ofNat 64 (8 * j)) 8 (BitVec.ofNat 64 j).toNat := ChunkWalk.wordAt_of_bytes fun i hi ↦ by
    have hl : 8 * j + i < lanes.length := by rw [show lanes.length = 32 by decide]; omega
    rw [add_ofNat_add, h _ hl]
    exact congrArg some ((by decide : ∀ j < 4, ∀ i < 8, ∀ hl : 8 * j + i < lanes.length, lanes[8 * j + i] = byteOf (BitVec.ofNat 64 j) i) j hj i hi hl)
  rwa [toNat_ofNat_of (by omega)] at h1

omit [Host] in
theorem sA : Shape (L (pd b)) [] [] (cA (pd b)) := sCut

/-- **The prologue.** -/
theorem atP (hp : Placed code k) (h : Clm A D c m S) (hb : padR m = b) (hsg : Sg (Fixs A D) (fillW A D c) m S [] m.dmem) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S []) (fun st ↦ ∃ g, AT A D c m S k b [] m.dmem (cP (pd b)) (fun g _ ↦ Arg c g) g st) ⟨m, Host.addrOf k⟩ := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hsg hp
  have hf := g0_fixed (fxOf (Fixs A D) (fillW A D c) m S [] m.dmem) (L (pd b)).F (Gj A D)
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have n {v : Nat} {b : BitVec 64} (h : WordAt m.dmem b 8 v) : (BitVec.ofNat 64 v).toNat = v := toNat_ofNat_of (ChunkWalk.word_lt h)
  have src := h.inv.src
  have ht := tab32_words src.tab
  have e := src.env
  have nu := src.nums
  have ve := src.vecs
  have gt := fun l hl ↦ (h.got l hl).1
  have cs := fun a ha ↦ word_of_bytes (src.consts a ha)
  have ln := fun j hj ↦ lanes_word src.lanes.1 (j := j) hj
  obtain ⟨⟨⟨cap, n1, n2, n3, -⟩, -⟩, ⟨cap', n6, n7, n8, -⟩, -⟩ := src.ntt
  have w7 : WordAt m.dmem (A.ntt + BitVec.ofNat 64 32) 8 A.tb.toNat := by have := word_usize n7; simp only [ProverAsm.Statement.Commit.off, add_ofNat_add] at this; exact this
  have w8 : WordAt m.dmem (A.ntt + BitVec.ofNat 64 40) 8 D.dim := by have := word_usize n8; simp only [ProverAsm.Statement.Commit.off, add_ofNat_add] at this; exact this
  have hE := enter (al := []) (bd := []) (k := k) C.ok C.con (words_ok ?_) ?_ (by simp) (by simp)
  · refine C.go sCut hE (by simp) noOwn (kE b) (by simp) (fun e he ↦ by simp only [eE, List.mem_singleton] at he; subst he; trivial) fun e he hcs SS st' hm hck hpc ↦ ?_
    simp only [eE, List.mem_singleton] at he
    subst he
    simp only [Ed.to, Bool.and_eq_true] at hck
    have q63 : gOf [(63, rspS (pd b))] ((cE (pd b)).envAt k (g0 (fxOf (Fixs A D) (fillW A D c) m S [] m.dmem) (L (pd b)).F (Gj A D)) m) 63 =
        g0 (fxOf (Fixs A D) (fillW A D c) m S [] m.dmem) (L (pd b)).F (Gj A D) 17 + BitVec.ofNat 64 8 := by
      obtain ⟨p1, p2, p3⟩ := base32 h hb C.ok rfl hf
      show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 ((1064 + pd b : Nat) : Int)).eval _) (BitVec.ofNat 64 (2 ^ 64 - 32))) (BitVec.ofNat 64 1056) = _
      rw [ev_ptr, sub64, and64]
      have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 1064 - BitVec.ofNat 64 1056 = x + BitVec.ofNat 64 8 := fun x ↦ by bv_omega
      exact (congrArg (· - BitVec.ofNat 64 1056) (round32 p3 p1 (by omega))).trans (e _)
    obtain ⟨g1, h1⟩ := C.to (B := cP0 (pd b)) (rx := []) (own := []) (P' := fun g _ ↦ Arg c g ∧ g 63 = g 17 + BitVec.ofNat 64 8 ∧ g 5 = A.env) hE sCut noOwn sCut hm hpc hck.1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨⟨(hf.regs .rdx).trans h.rdx, (hf.regs .rsi).trans h.rsi⟩, q63, (hf.regs .rdi).trans h.rdi⟩
    refine .done _ ⟨_, reRet (r := 26) (regs := (cP (pd b)).regs) (weaken (P' := fun g _ ↦ Arg c g) h1 fun q ↦ q.1) (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl rfl
        (by cases b <;> decide +kernel) ?_⟩
    have hr := h1.m.regs
    have hP := h1.p.p
    have hE := h1.p.con 18 (by decide) (show 18 < 50 by decide)
    intro q hq
    have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (1104 + pd b)), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .ptr 1 0)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ((hr .rsp _ rfl).trans hP.2.1).trans rfl
    · exact hr .rbp _ rfl
    · exact hr .rdx _ rfl
    · exact hr .rsi _ rfl
    · exact (((hr .rdi _ rfl).trans hP.2.2).trans hE.symm).trans ((z _).symm.trans rfl)
  · rw [show (L (pd b)).words = (L 8).words from rfl]
    simp only [L, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨fun w hw ↦ ?_, ⟨trivial, wordAt_of (nu (A.winP, 1024) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (ve (A.occV, A.occB, D.occ.size) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (A.occV, A.occB, D.occ.size) (by simp)).2.2 rfl (n (ve (A.occV, A.occB, D.occ.size) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (ve (A.nzV, A.nzB, D.nz.length) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (A.nzV, A.nzB, D.nz.length) (by simp)).2.2 rfl (n (ve (A.nzV, A.nzB, D.nz.length) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (nu (A.lwP, 10) (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (word_usize n2) rfl rfl⟩, ⟨trivial, wordAt_of (word_usize n3) rfl (n (word_usize n3))⟩,
      ⟨trivial, wordAt_of w7 rfl rfl⟩, ⟨trivial, wordAt_of w8 rfl (n w8)⟩,
      ⟨trivial, wordAt_of (nu (A.ldP, D.dim) (by simp)) (z _) (n (nu (A.ldP, D.dim) (by simp)))⟩, ⟨trivial, wordAt_of (nu (A.rowsP, 2 ^ D.k) (by simp)) (z _) (n (nu (A.rowsP, 2 ^ D.k) (by simp)))⟩,
      ⟨trivial, wordAt_of (nu (A.stripP, 16) (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (nu (A.stageP, A.stage.toNat) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (nu (A.keepP, 2 ^ D.k * 1024) (by simp)) (z _) (n (nu (A.keepP, 2 ^ D.k * 1024) (by simp)))⟩,
      ⟨trivial, wordAt_of (ln 0 (by decide)) rfl rfl⟩, ⟨trivial, wordAt_of (ln 1 (by decide)) rfl rfl⟩, ⟨trivial, wordAt_of (ln 2 (by decide)) rfl rfl⟩, ⟨trivial, wordAt_of (ln 3 (by decide)) rfl rfl⟩,
      ⟨trivial, wordAt_of (ht 0 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 1 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 2 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 3 (by decide)) rfl ?_⟩,
      ⟨trivial, wordAt_of (cs (".LCPI688_1", 4) (by simp [consts])) (z _) rfl⟩, ⟨trivial, wordAt_of (cs (".LCPI688_2", 8) (by simp [consts])) (z _) rfl⟩,
      ⟨trivial, wordAt_of (cs (".LCPI688_3", 12) (by simp [consts])) (z _) rfl⟩, ⟨trivial, wordAt_of (cs (".LCPI688_4", 63) (by simp [consts])) (z _) rfl⟩,
      ⟨trivial, wordAt_of (cs (".LCPI688_5", 16) (by simp [consts])) (z _) rfl⟩,
      ⟨trivial, wordAt_of (gt "malloc" (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (gt "free" (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (gt "memcpy" (by simp)) (z _) rfl⟩,
      fun _ hw ↦ by cases hw⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hi := List.mem_range.mp hi
      refine ⟨rfl, wordAt_of (e i _ (List.getElem?_eq_getElem (show i < [A.winP, A.occV, A.nzV, A.lwP, A.ntt, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP].length from hi))) rfl ?_⟩
      refine congrArg BitVec.toNat ((ev_ptr (o := 0)).trans ((z _).trans ?_))
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    all_goals (show (BitVec.ofNat 64 _).toNat = _; decide +kernel)
  · intro r hr
    rw [show (L (pd b)).labs = [(".LCPI688_0", 12), (".LCPI688_6", 13), (".LCPI688_1", 14), (".LCPI688_2", 15), (".LCPI688_3", 16), (".LCPI688_4", 17), (".LCPI688_5", 18),
      (gotLabel "malloc", 19), (gotLabel "free", 20), (gotLabel "memcpy", 21)] from rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

end

end ProverX64V3Clmul.Whir.FillStrips
