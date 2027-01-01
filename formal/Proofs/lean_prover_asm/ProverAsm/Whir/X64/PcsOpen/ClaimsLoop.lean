module

public import ProverAsm.Whir.X64.PcsOpen.ClaimsCopy
import all ProverAsm.Whir.X64.PcsOpen.Edges
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Contract.Layout.ArgsUnique

/-!
# `pcs::open`: one turn of the loop that copies the claims

`store`: the code writes the seven words of a claim. `to_c216`: the copy of a point that is not empty. `loop_step`: one turn; `copy_run`: the whole loop.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The words of a list, from their bytes. -/
theorem us_of_bytes {d : DataMem} : ∀ {ws : List Nat} {b : BitVec 64}, (∀ w ∈ ws, w < 2 ^ 64) → BytesAt d b (wordsLE ws) → ∀ j (h : j < ws.length), UsizeAt d (b + BitVec.ofNat 64 (8 * j)) ws[j]
  | [], _, _, _, j, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, b, hw, hb, j, h => by
    have hb' : BytesAt d b (LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64 ++ wordsLE ws) := hb
    cases j with
    | zero => exact ⟨hw w List.mem_cons_self, by
        exact ProverAsm.Contract.Layout.bytes_mid (l1 := []) (l2 := wordsLE ws) hb'⟩
    | succ j =>
      have ht : BytesAt d (b + BitVec.ofNat 64 8) (wordsLE ws) := by
        have := ProverAsm.Contract.Layout.bytes_mid (l1 := LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64) (l2 := []) (by rw [List.append_nil]; exact hb')
        rwa [NativeRustc.length_wordBytes] at this
      have := us_of_bytes (fun x hx => hw x (List.mem_cons_of_mem _ hx)) ht j (Nat.lt_of_succ_lt_succ h)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * j = 8 * (j + 1) by omega] at this

theorem toBytes_words (x : E) : x.toBytes = wordsLE (ProverAsm.Statement.limbWords x) := by
  simp [wordsLE, ProverAsm.Statement.limbWords, E.toBytes, K.toBytes]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k Sg : Nat} {Stp : MachineState → Prop}

/-- **The held blocks in another order**, with a part of their content. -/
theorem HeapAt.reorder {new new' : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)} {d : MachineData} (h : HeapAt rt S σ0 m0 [] new txt d) (hp : new.Perm new') (ht : ∀ t ∈ txt', t ∈ txt) :
    HeapAt rt S σ0 m0 [] new' txt' d := by
  obtain ⟨⟨τ, h1⟩, h2, h3⟩ := h
  have hm : ∀ x, x ∈ new' ↔ x ∈ new := fun x => hp.symm.mem_iff
  refine ⟨⟨τ, { h1 with live := fun b => (h1.live b).trans (by rw [hm]), base := fun b hb => h1.base b ((hm b).mp hb), fresh := fun b hb => h1.fresh b ((hm b).mp hb), txt := fun t h => ?_ }⟩, h2, ?_⟩
  · obtain ⟨⟨b, hb, hi⟩, hby⟩ := h1.txt t (ht t h)
    exact ⟨⟨b, (hm b).mpr hb, hi⟩, hby⟩
  · exact (hp.pairwise_iff fun {x y} h => by unfold Apart at h ⊢; omega).mp h3

/-- A word of the caller's claim `i`, at any time before the opening. -/
theorem claim_word (hE : Entry rt S σ0 a m0) {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {d : MachineData} (hH : HeapAt rt S σ0 m0 [] new txt d) {i o n : Nat} (hi : i < a.rest.length) (ho : o + 8 ≤ 56)
    (hu : UsizeAt m0.dmem (off (off a.claims (56 * i)) o) n) : UsizeAt d.dmem (off (off a.claims (56 * i)) o) n := by
  have hcl : (a.claims, stackClaimBytes * a.rest.length) ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
  obtain ⟨f1, f2, -⟩ := read_facts hE hcl
  have hmap := read_mapped hE hcl
  obtain ⟨⟨τ, h⟩, -⟩ := hH
  have e : ∀ j, off (off a.claims (56 * i)) o + BitVec.ofNat 64 j = a.claims + BitVec.ofNat 64 (56 * i + o + j) := fun j => by
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.of_eq hu fun j hj => h.mem ?_ ?_
  · rw [e]
    have hb : 56 * i + o + j < stackClaimBytes * a.rest.length := by show _ < 56 * _; omega
    rintro (h1 | h1 | ⟨_, h1, _⟩)
    · exact f2 _ hb h1
    · have h2 := hmap _ hb
      rw [Option.isNone_iff_eq_none.mp h1] at h2; cases h2
    · cases h1
  · rw [e]
    exact Fragment.not_scratchRet_of_offStack hE.rtPre.1 f1 (inRange_lt (by show _ < 56 * _; omega))

/-- **The caller's claim `i`**: its seven words but the capacity, and its point in its buffer. -/
structure ClaimSrc (a : PcsOpenArgs) (m0 : MachineData) (i : Nat) (c : StackPoint) (ptr : BitVec 64) : Prop where
  get : (given a)[i]? = some c
  ptrAt : UsizeAt m0.dmem (off (off a.claims (56 * i)) 8) ptr.toNat
  lenAt : UsizeAt m0.dmem (off (off a.claims (56 * i)) 16) c.lowPoint.length
  offAt : UsizeAt m0.dmem (off (off a.claims (56 * i)) 24) c.offset
  val : ∀ j (h : j < 3), UsizeAt m0.dmem (off (off a.claims (56 * i)) (32) + BitVec.ofNat 64 (8 * j)) ((ProverAsm.Statement.limbWords c.value)[j]'h)
  pt : EsAt m0.dmem ptr c.lowPoint
  reg : (ptr, 24 * c.lowPoint.length) ∈ a.regions

theorem claim_src (hE : Entry rt S σ0 a m0) {i : Nat} (hi : i < a.rest.length) : ∃ c ptr, ClaimSrc a m0 i c ptr := by
  obtain ⟨-, hl, hc⟩ := hE.cls
  have hi1 : i < (a.rest.map (pointOf a.μ)).length := by rwa [List.length_map]
  have hi2 : i < a.claimPtrs.length := by rw [hl]; exact hi1
  obtain ⟨⟨⟨cap, -, h8, h16, -⟩, hp⟩, h24, h32⟩ := hc i hi1 hi2
  refine ⟨(a.rest.map (pointOf a.μ))[i], a.claimPtrs[i], List.getElem?_eq_getElem hi1, h8, h16, h24, fun j hj => ?_, hp, ?_⟩
  · rw [toBytes_words] at h32
    have hw : ∀ w ∈ ProverAsm.Statement.limbWords ((a.rest.map (pointOf a.μ))[i]).value, w < 2 ^ 64 := fun w hw => by
      simp only [ProverAsm.Statement.limbWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact UInt64.toNat_lt _
    exact us_of_bytes hw h32 j hj
  · unfold PcsOpenArgs.regions
    refine List.mem_append_right _ (List.mem_map.mpr ⟨(a.claimPtrs[i], a.rest[i]), ?_, by simp⟩)
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi2], by simp⟩

/-- **The seven words of a claim are written** into its slot, region `r`: the next claim is copied. -/
theorem store (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {r c : Nat} {ps : List (BitVec 64 × StackPoint)} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hA2 : (A.regions g)[r]? = some (off (g 45) (56 * ps.length), 56) ∧ A.born = [r])
    (hck : (writesWithin Sy [dF, (r, 0, 56)] && cutOk A && limOk A [dF, (r, 0, 56)]) = true) {vs : List Sym} (hf : foundAll r vs Sy = true) {p : BitVec 64} {cl : StackPoint}
    (hv : vs.map (·.eval (A.envAt k g st.data)) = (claimWords p cl).map (BitVec.ofNat 64)) (hw : ∀ w ∈ claimWords p cl, w < 2 ^ 64) (hi : ps.length ≤ a.rest.length)
    (hLc : (Whir.ladderShape a.μ a.ρ).length ≤ c) (hH : HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [(p, cl)])) (slotText (g 45) ps ++ (ptText (ps ++ [(p, cl)]) ++ ladText a g)) st.data) :
    HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [(p, cl)])) (copyText a g (ps ++ [(p, cl)])) st1.data := by
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hww, hcA⟩, hl⟩ := hck
  have r7 : (A.envAt k g st.data).regions[r]? = some (off (g 45) (56 * ps.length), 56) := hA2.1
  obtain ⟨⟨τ, h⟩, -, hpw⟩ := id hH
  have hx : (g 45, 56 * (a.rest.length + 1)) ∈ copyBlocks a g c (ps ++ [(p, cl)]) := List.mem_cons_self
  have bw : NoWrap (g 45) (56 * (a.rest.length + 1)) := (h.rtAt.2.1.2.2 _ (h.mem_live hx)).2.1
  have e7 : (off (g 45) (56 * ps.length)).toNat = (g 45).toNat + 56 * ps.length := by
    unfold NoWrap at bw; rw [off]; exact toNat_add_ofNat _ _ (by omega)
  have hb : BornIn A g (copyBlocks a g c (ps ++ [(p, cl)])) := fun r' hr b n hrn => by
    rw [hA2.2, List.mem_singleton] at hr
    subst hr
    have hrn' : (A.envAt k g st.data).regions[_]? = some (b, n) := hrn
    rw [r7] at hrn'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrn')
    exact ⟨_, hx, fun i hi' => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt (by omega)⟩
  have hlim := rangeOk_of hA hcA hb hl
  -- a byte of the held blocks that is not in the slot is not written
  have keep : ∀ b ∈ copyBlocks a g c (ps ++ [(p, cl)]), ∀ q, InRange b.1 b.2 q → (q.toNat < (g 45).toNat + 56 * ps.length ∨ (g 45).toNat + 56 * ps.length + 56 ≤ q.toNat) →
      ¬ InLim (A.envAt k g st.data) [dF, (r, 0, 56)] q := by
    rintro b hb' q hq hne ⟨r', hr, x, n, hrx, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hl0 : ∀ q ∈ [dF], RangeOk A g ([] : List (BitVec 64 × Nat)) q := fun q hq => by
        rw [List.mem_singleton.mp hq]
        exact .inl ⟨rs_low (cutOk_spec hcA).1 (by decide), by decide⟩
      exact h.st_off (stOk hE fun _ h => no_old h) hb' hq ((range_ok hE hS hA.fixed (d := st.data) hl0 ⟨_, List.mem_singleton_self _, x, n, hrx, h1, h2⟩).resolve_right fun ⟨_, h, _⟩ => List.not_mem_nil h)
    · rw [r7] at hrx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrx)
      simp only at h1 h2
      omega
  have slot : ∀ b ∈ ptBlocks (ps ++ [(p, cl)]) ++ ladBlocks g c, ∀ q, InRange b.1 b.2 q → q.toNat < (g 45).toNat + 56 * ps.length ∨ (g 45).toNat + 56 * ps.length + 56 ≤ q.toNat := fun b hb' q hq => by
    have hap := (List.pairwise_cons.mp hpw).1 b hb'
    have hnw := (h.rtAt.2.1.2.2 _ (h.mem_live (List.mem_cons_of_mem _ hb'))).2.1
    rw [Sym.inRange_iff hnw] at hq
    unfold Apart at hap
    simp only at hap
    omega
  refine heap_leaf hE hS (fun _ h => no_old h) hA hm hww hlim hH fun t ht => ?_
  rw [copyText, slotText_append, List.append_assoc] at ht
  rcases List.mem_append.mp ht with ht | ht
  · refine .inl ⟨List.mem_append_left _ ht, fun j hj => ?_⟩
    obtain ⟨i, hi', rfl⟩ := List.mem_mapIdx.mp ht
    have hlen : j < 56 := by
      rw [ProverAsm.Bus.X64.Balance.length_wordsLE, claimWords_length] at hj; omega
    have e : off (g 45) (56 * i) + BitVec.ofNat 64 j = g 45 + BitVec.ofNat 64 (56 * i + j) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e' : (off (g 45) (56 * i) + BitVec.ofNat 64 j).toNat = (g 45).toNat + (56 * i + j) := by
      unfold NoWrap at bw; rw [e]; exact toNat_add_ofNat _ _ (by omega)
    exact keep _ hx _ (by rw [e]; exact inRange_lt (by omega)) (.inl (by
      show (off (g 45) (56 * i) + BitVec.ofNat 64 j).toNat < _
      rw [e']; omega))
  · rcases List.mem_append.mp ht with ht | ht
    · obtain rfl := List.mem_singleton.mp ht
      refine .inr ⟨⟨_, hx, 56 * ps.length, rfl, ?_⟩, ?_⟩
      · rw [ProverAsm.Bus.X64.Balance.length_wordsLE, claimWords_length]; simp only; omega
      · exact us_bytes (us_at hm r7 (by have := congrArg List.length hv; rw [List.length_map, List.length_map, claimWords_length] at this; omega) hf hv hw)
    · refine .inl ⟨List.mem_append_right _ ht, fun j hj => ?_⟩
      have hb' : ∃ b ∈ ptBlocks (ps ++ [(p, cl)]) ++ ladBlocks g c, InRange b.1 b.2 (t.1 + BitVec.ofNat 64 j) := by
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp ht
          exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx', rfl⟩), inRange_lt (by rw [ptBytes_length] at hj; exact hj)⟩
        · simp only [ladText, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · refine ⟨_, List.mem_append_right _ List.mem_cons_self, inRange_lt ?_⟩
            rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map] at hj; simp only; omega
          · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), inRange_lt ?_⟩
            rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map] at hj; simp only; omega
      obtain ⟨b, hb1, hb2⟩ := hb'
      exact keep b (List.mem_cons_of_mem _ hb1) _ hb2 (slot b hb1 _ hb2)

omit [Host] in
/-- The point's length fits: its bytes do not wrap around. -/
theorem src_len {i : Nat} {cl : StackPoint} {ptr : BitVec 64} (h : ClaimSrc a m0 i cl ptr) : 24 * cl.lowPoint.length < 2 ^ 64 + 1 := by
  have := h.pt.1; unfold NoWrap at this; omega

omit [Host] in
theorem src_words {i : Nat} {cl : StackPoint} {ptr p : BitVec 64} (h : ClaimSrc a m0 i cl ptr) : ∀ w ∈ claimWords p cl, w < 2 ^ 64 := fun w hw => by
  simp only [claimWords, ProverAsm.Statement.limbWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.lenAt.1
  · exact BitVec.isLt _
  · exact h.lenAt.1
  · exact h.offAt.1
  all_goals exact UInt64.toNat_lt _

/-- **The state after claim `ps.length`** goes to the loop's head or to its end. -/
theorem after_store (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hn : a.rest.length < 512) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hcA : cutOk A = true) {c : Nat} {ps : List (BitVec 64 × StackPoint)} {p : BitVec 64 × StackPoint} (hC : Copied a m0 g c (ps ++ [p])) (hi : ps.length < a.rest.length)
    (h51 : g 51 = BitVec.ofNat 64 (56 * ps.length + 32)) (h52 : g 52 = BitVec.ofNat 64 ps.length) (h53 : g 53 = off a.claims (56 * ps.length)) (h54 : g 54 = off (g 45) (56 * ps.length))
    (hH : HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [p])) (copyText a g (ps ++ [p])) st1.data) {b : Bool} (hcond : CmpOp.eq.apply .W64 (g 8) (BinOp.add.apply .W64 (g 52) 1#64) = b)
    (hpc : st1.pc = Host.addrOf (k + if b then 221 else 198)) (hok : if b then edgeOk2 [] A c221 6 Sy [dF, (7, 0, 56)] = true else edgeOk2 σ198 A c198 6 Sy [dF, (7, 0, 56)] = true)
    (hck : limOk A [dF, (7, 0, 56)] = true) :
    (∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 (ps.length + 1)) g st1) ∨ ∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st1 := by
  have hg8 : g 8 = BitVec.ofNat 64 a.rest.length := by
    rw [show g 8 = _ from hA.fixed.regs .r8, ← hE.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hg2 : g 2 = a.claims := (hA.fixed.regs .rcx).trans hE.rcx
  have hb : b = decide (a.rest.length = ps.length + 1) := by
    rw [hg8, h52] at hcond
    have : ∀ n m : Fin 513, CmpOp.eq.apply .W64 (BitVec.ofNat 64 n.val) (BinOp.add.apply .W64 (BitVec.ofNat 64 m.val) 1#64) = decide (n.val = m.val + 1) := by
      intro n m
      rw [show BinOp.add.apply .W64 (BitVec.ofNat 64 m.val) 1#64 = BitVec.ofNat 64 (m.val + 1) by rw [add64, ← BitVec.ofNat_add]]
      show decide _ = _
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg BitVec.toNat h
      simp [low] at this
      omega
    exact hcond.symm.trans (this ⟨_, by omega⟩ ⟨_, by omega⟩)
  cases b with
  | true =>
    have he : a.rest.length = ps.length + 1 := of_decide_eq_true hb.symm
    exact .inr ⟨_, next (P' := Q221 rt S σ0 a m0) (B := c221) (σ := []) hE hS hA hm hpc hok (by rw [hcA, hck]; decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨c, ps ++ [p], ⟨⟨hC.lad.mu, hC.lad.arr, hC.lad.cnt, hC.lad.al, hC.lad.len, hC.lad.size, hC.lad.caps⟩, hC.ood, hC.count, hC.al, hC.done, hC.le, hC.ptrs⟩, by rw [List.length_append]; exact he.symm, hH⟩⟩
  | false =>
    have he : a.rest.length ≠ ps.length + 1 := of_decide_eq_false hb.symm
    have e51 : gOf σ198 (A.envAt k g st.data) 51 = BitVec.ofNat 64 (56 * (ps.length + 1) + 32) := by
      show BinOp.add.apply .W64 (g 51) 56#64 = _
      rw [h51, add64, ← BitVec.ofNat_add, show 56 * ps.length + 32 + 56 = 56 * (ps.length + 1) + 32 by omega]
    have e53 : gOf σ198 (A.envAt k g st.data) 53 = off a.claims (56 * (ps.length + 1)) := by
      show BinOp.add.apply .W64 (g 53) 56#64 = _
      rw [h53, add64, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have e54 : gOf σ198 (A.envAt k g st.data) 54 = off (g 45) (56 * (ps.length + 1)) := by
      show BinOp.add.apply .W64 (g 54) 56#64 = _
      rw [h54, add64, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    refine .inl ⟨_, next (P' := Q198 rt S σ0 a m0 (ps.length + 1)) (B := c198) (σ := σ198) hE hS hA hm hpc hok (by rw [hcA, hck]; decide +kernel) ?_ ?_
      ⟨c, ps ++ [p], ⟨⟨hC.lad.mu, hC.lad.arr, hC.lad.cnt, hC.lad.al, hC.lad.len, hC.lad.size, hC.lad.caps⟩, hC.ood, hC.count, hC.al, hC.done, hC.le, hC.ptrs⟩, by rw [List.length_append]; rfl, ?_, ?_, ?_, ?_, ?_, hH⟩⟩
    · exact fresh_claim (i := ps.length + 1) hE hS hA hcA (fun j hj => gOf_low (by decide) hj) rfl (by decide +kernel) ⟨rfl, rfl⟩ e53 (b := g 45) e54 (by omega) hH List.mem_cons_self
    · intro q hq
      simp only [c198, loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hx : ∀ x : BitVec 64, x + BitVec.ofNat 64 (56 * (ps.length + 1) + 32) = off x (56 * (ps.length + 1)) + BitVec.ofInt 64 32 := fun x => by
        rw [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl
      rcases hq with rfl | rfl
      · show BinOp.add.apply .W64 (g 2) (gOf σ198 (A.envAt k g st.data) 51) = gOf σ198 (A.envAt k g st.data) 53 + _
        rw [e51, e53, hg2, add64]; exact hx _
      · show BinOp.add.apply .W64 (g 45) (gOf σ198 (A.envAt k g st.data) 51) = gOf σ198 (A.envAt k g st.data) 54 + _
        rw [e51, e54, add64]; exact hx _
    · rw [List.length_append]; exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi) fun h => he h.symm
    · rw [List.length_append]; exact e51
    · rw [List.length_append]
      show BinOp.add.apply .W64 (g 52) 1#64 = _
      rw [h52, add64, ← BitVec.ofNat_add]; rfl
    · rw [List.length_append]; exact e53
    · rw [List.length_append]; exact e54

/-- A claim more is copied, at the address `p`. -/
theorem Copied.add {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)} (h : Copied a m0 g c ps) {cl : StackPoint} {ptr p : BitVec 64} (hs : ClaimSrc a m0 ps.length cl ptr) (hi : ps.length < a.rest.length)
    (hp : p ≠ 0 ∧ p.toNat % 8 = 0 ∧ (cl.lowPoint.length = 0 → p = 8)) : Copied a m0 g c (ps ++ [(p, cl)]) where
  lad := h.lad
  ood := h.ood
  count := h.count
  al := h.al
  done := by
    have h1 : ps.length < (given a).length := by rw [given_length]; exact hi
    have h2 : (given a)[ps.length] = cl := by have := hs.get; rw [List.getElem?_eq_getElem h1] at this; exact Option.some.inj this
    rw [List.map_append, h.done, List.length_append, List.length_singleton, List.take_succ_eq_append_getElem h1, h2]; rfl
  le := by rw [List.length_append]; exact hi
  ptrs := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.ptrs x hx
    · rw [List.mem_singleton.mp hx]; exact hp

/-- The values that the loop's cuts load from the caller's claim. -/
theorem claim_load (hE : Entry rt S σ0 a m0) {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hArs : A.rs = loopRs) {i : Nat} (h53 : g 53 = off a.claims (56 * i)) (hi : i < a.rest.length)
    {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} (hH : HeapAt rt S σ0 m0 [] new txt d) {o n : Nat} (ho : o + 8 ≤ 56) (hu : UsizeAt m0.dmem (off (off a.claims (56 * i)) o) n) :
    (A.envAt k g d).load 6 o 8 = BitVec.ofNat 64 n := by
  refine load_usize (b := off a.claims (56 * i)) ?_ (claim_word hE hH hi ho hu)
  refine Env.base_eq (n := 56) ?_
  show (A.regions g)[6]? = _
  rw [Cut.regions_get, hArs]; show some (g 53, 56) = _; rw [h53]

omit [Host] in
theorem mul64 (x y : BitVec 64) : BinOp.mul.apply .W64 x y = x * y := by
  show ext .W64 (low .W64 x * low .W64 y) = _
  rw [ext64, low64, low64]

/-- The loop's two addresses are its regions'. -/
theorem loop_al {B : Cut2} (hB : B.aliases = loopAl) (hBr : B.rs = loopRs) {g : Nat → BitVec 64} {d : MachineData} {i : Nat} (hg2 : g 2 = a.claims) (h51 : g 51 = BitVec.ofNat 64 (56 * i + 32)) (h53 : g 53 = off a.claims (56 * i))
    (h54 : g 54 = off (g 45) (56 * i)) : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hx : ∀ x : BitVec 64, x + BitVec.ofNat 64 (56 * i + 32) = off x (56 * i) + BitVec.ofInt 64 32 := fun x => by rw [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl
  have b6 : (B.envAt k g d).base 6 = g 53 := Env.base_eq (n := 56) (by show (B.regions g)[6]? = _; rw [Cut.regions_get, hBr]; rfl)
  have b7 : (B.envAt k g d).base 7 = g 54 := Env.base_eq (n := 56) (by show (B.regions g)[7]? = _; rw [Cut.regions_get, hBr]; rfl)
  rw [hB] at hq
  simp only [loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.add.apply .W64 (g 2) (g 51) = (B.envAt k g d).base 6 + _
    rw [b6, h51, h53, hg2, add64]; exact hx _
  · show BinOp.add.apply .W64 (g 45) (g 51) = (B.envAt k g d).base 7 + _
    rw [b7, h51, h54, add64]; exact hx _

/-- What the cuts of a point that is not empty keep. -/
structure PtG (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (c : Nat) (ps : List (BitVec 64 × StackPoint)) (cl : StackPoint) (ptr : BitVec 64) : Prop where
  copied : Copied a m0 g c ps
  lt : ps.length < a.rest.length
  src : ClaimSrc a m0 ps.length cl ptr
  pos : 0 < cl.lowPoint.length
  g51 : g 51 = BitVec.ofNat 64 (56 * ps.length + 32)
  g52 : g 52 = BitVec.ofNat 64 ps.length
  g53 : g 53 = off a.claims (56 * ps.length)
  g54 : g 54 = off (g 45) (56 * ps.length)
  g58 : g 58 = BitVec.ofNat 64 cl.lowPoint.length
  g59 : g 59 = BitVec.ofNat 64 cl.offset

/-- The facts at 209: `malloc`'s answer for the point. -/
def Q209 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps cl ptr, PtG a m0 g c ps cl ptr ∧ ps.length = i ∧ g 56 = BitVec.ofNat 64 (24 * cl.lowPoint.length) ∧ g 57 = ptr ∧
    (g 55 = 0 ∧ NullAt m0 k 209 d ∨ g 55 ≠ 0 ∧ (g 55).toNat % 8 = 0 ∧ HeapAt rt S σ0 m0 [] ((g 55, 24 * cl.lowPoint.length) :: copyBlocks a g c ps) (copyText a g ps) d)

/-- The facts at 216: the point is copied. -/
def Q216 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps cl ptr, PtG a m0 g c ps cl ptr ∧ ps.length = i ∧ g 55 ≠ 0 ∧ (g 55).toNat % 8 = 0 ∧
    HeapAt rt S σ0 m0 [] ((g 55, 24 * cl.lowPoint.length) :: copyBlocks a g c ps) ((g 55, ptBytes cl) :: copyText a g ps) d

omit [Host] in
/-- The bytes at a place that holds a list. -/
theorem bytesOf_eq {d : DataMem} {p : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d p bs) (hn : bs.length = n) : NativeRustcX64.bytesOf d p n = bs := by
  subst hn
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 => ?_
  have e : d[p + BitVec.ofNat 64 i]? = some bs[i] := h i h2
  simp [NativeRustcX64.bytesOf, e]

omit [Host] in
/-- What the copy holds so far is in its blocks. -/
theorem copy_in {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)} (hi : ps.length ≤ a.rest.length + 1) (hc : (Whir.ladderShape a.μ a.ρ).length ≤ c) : ∀ t ∈ copyText a g ps, ∃ x ∈ copyBlocks a g c ps, TxtIn t x := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨i, hi', rfl⟩ := List.mem_mapIdx.mp ht
    exact ⟨_, List.mem_cons_self, 56 * i, rfl, by rw [ProverAsm.Bus.X64.Balance.length_wordsLE, claimWords_length]; simp only; omega⟩
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact ⟨(x.1, 24 * x.2.lowPoint.length), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)), TxtIn.self (x.1, 24 * x.2.lowPoint.length) _ (Nat.le_of_eq (ptBytes_length _))⟩
  · simp only [ladText, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), TxtIn.self (g 40, 8 * c) _ (by rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]; simp only; omega)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), TxtIn.self (g 41, 8 * c) _ (by rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]; simp only; omega)⟩

/-- **From the copied point**: to the next claim. -/
theorem slot_step (hp : NativeRustcX64.Placed code k) (hS : 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) {i : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c216 (Q216 rt S σ0 a m0 i) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 (i + 1)) g st) ∨ ∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) st := by
  obtain ⟨c, ps, cl, ptr, hG, rfl, hne, hal, hH⟩ := hA.p
  have hC := hG.copied
  have hs := hG.src
  have hi := hG.lt
  have hv0 := hs.val 0 (by decide)
  have hv1 := hs.val 1 (by decide)
  have hv2 := hs.val 2 (by decide)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hv0 hv1 hv2
  have l32 := claim_load (k := k) hE (A := c216) rfl hG.g53 hi hH (o := 32) (by decide) hv0
  have l40 := claim_load (k := k) hE (A := c216) rfl hG.g53 hi hH (o := 40) (by decide) hv1
  have l48 := claim_load (k := k) hE (A := c216) rfl hG.g53 hi hH (o := 48) (by decide) hv2
  have hC' : Copied a m0 g c (ps ++ [(g 55, cl)]) := hC.add hs hi ⟨hne, hal, fun h => absurd h (Nat.ne_of_gt hG.pos)⟩
  have hb0 : ptBlocks (ps ++ [(g 55, cl)]) = ptBlocks ps ++ [(g 55, 24 * cl.lowPoint.length)] := by rw [ptBlocks_append, ite_eq_left hG.pos]
  have ht0 : ptText (ps ++ [(g 55, cl)]) = ptText ps ++ [(g 55, ptBytes cl)] := by rw [ptText_append, ite_eq_left hG.pos]
  have hH' : HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [(g 55, cl)])) (slotText (g 45) ps ++ (ptText (ps ++ [(g 55, cl)]) ++ ladText a g)) st.data := by
    refine hH.reorder ?_ fun t ht => ?_
    · rw [copyBlocks, copyBlocks, hb0, List.append_assoc]
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.perm_middle.symm))
    · rw [ht0] at ht
      simp only [copyText, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      tauto
  have hv : [Sym.var 58, .var 55, .var 58, .var 59, .load 6 32 8, .load 6 40 8, .load 6 48 8].map (·.eval (c216.envAt k g st.data)) = (claimWords (g 55) cl).map (BitVec.ofNat 64) := by
    show [g 58, g 55, g 58, g 59, (c216.envAt k g st.data).load 6 32 8, (c216.envAt k g st.data).load 6 40 8, (c216.envAt k g st.data).load 6 48 8] = _
    rw [hG.g58, hG.g59, l32, l40, l48]
    simp [claimWords, ProverAsm.Statement.limbWords]
  refine hA.walk hp w216 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have hst := store hE hS hA hm ⟨by rw [Cut.regions_get]; exact congrArg (fun x => some (x, 56)) hG.g54, rfl⟩ (by decide +kernel) (by decide +kernel) hv (src_words hs) (Nat.le_of_lt hi) hC.lad.size.2.2 hH'
    exact .done _ (after_store hE hS hn hA hm (by decide +kernel) hC' hi hG.g51 hG.g52 hG.g53 hG.g54 hst (b := true) hcd.1 hpc e221c (by decide +kernel))
  · have hst := store hE hS hA hm ⟨by rw [Cut.regions_get]; exact congrArg (fun x => some (x, 56)) hG.g54, rfl⟩ (by decide +kernel) (by decide +kernel) hv (src_words hs) (Nat.le_of_lt hi) hC.lad.size.2.2 hH'
    exact .done _ (after_store hE hS hn hA hm (by decide +kernel) hC' hi hG.g51 hG.g52 hG.g53 hG.g54 hst (b := false) hcd.1 hpc e198c (by decide +kernel))

/-- **From `malloc`'s answer for a point**: to the next claim, or the stop. -/
theorem point_step (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c209 (Q209 k rt S σ0 a m0 i) g st) :
    Eventually (step1 Host.exe) (fun st => ((∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 (i + 1)) g st) ∨ ∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, cl, ptr, hG, rfl, h56, h57, hH⟩ := hA.p
  have hg2 : g 2 = a.claims := (hA.fixed.regs .rcx).trans hE.rcx
  have hC := hG.copied
  refine ProverAsm.Runtime.At2.walkReach hp hA w209 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ hr => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_, trivial⟩
  · obtain ⟨-, hN⟩ | ⟨h0, -⟩ := hH
    · exact hStp.stop (by decide) hA.pc hN hr (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e378 w378 (.inr ⟨rfl, rfl⟩))
    · exact absurd ((test_zero hcd.1).mp rfl) h0
  obtain ⟨h0, -⟩ | ⟨hne, hal, hH⟩ := hH
  · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
  have hnw := hG.src.pt.1
  unfold NoWrap at hnw
  have h0p : 24 * cl.lowPoint.length < 2 ^ 64 := by have := hG.pos; omega
  have hH1 := heap_frame hE hS hA (by decide +kernel) hm (by decide +kernel) hH
  have hrdi : reg st1.data .rdi = g 55 := hm.regs .rdi _ rfl
  have hrsi : reg st1.data .rsi = ptr := (hm.regs .rsi _ rfl).trans h57
  have hrdx : (reg st1.data .rdx).toNat = 24 * cl.lowPoint.length := by
    rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ rfl).trans h56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0p]
  have hb : BornIn c209 g (copyBlocks a g c ps) := fun r hr b n hrn' => by
    have hr : r = 7 := by simpa [c209] using hr
    subst hr
    have hrn' : some (g 54, 56) = some (b, n) := hrn'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrn')
    have := hG.lt
    exact ⟨_, List.mem_cons_self, fun i hi' => by rw [hG.g54, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt (by simp only; omega)⟩
  have hreg := hE.regs.1 (ptr, 24 * cl.lowPoint.length) (by simp [hG.src.reg])
  have hpm : Mapped m0.dmem ptr (24 * cl.lowPoint.length) := by
    have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hG.src.pt.2
    rwa [show (cl.lowPoint.flatMap E.toBytes).length = 24 * cl.lowPoint.length from ptBytes_length cl] at this
  have hne2 : ∀ x ∈ copyBlocks a g c ps, x ≠ (g 55, 24 * cl.lowPoint.length) := fun x hx he => by
    have h1 := (List.pairwise_cons.mp hH.2.2).1 x hx
    rw [he] at h1
    unfold Apart at h1
    have := hG.pos
    simp only at h1
    omega
  have hbytes : NativeRustcX64.bytesOf m0.dmem ptr (24 * cl.lowPoint.length) = ptBytes cl := by
    exact bytesOf_eq hG.src.pt.2 (ptBytes_length cl)
  refine Eventually.bind (memcpy_call (Stp := Stp) (new' := copyBlocks a g c ps) (P' := Q216 rt S σ0 a m0 ps.length) hcpy hSg hE (fun _ h => no_old h) hA hm hpc rfl e216 (by decide +kernel) hH1
    (s := ptr) (n := 24 * cl.lowPoint.length) (by rw [hrdi]; exact List.mem_cons_self) hrsi hrdx hpm hG.src.pt.1 (fun i hi => ?_) (fun x hx => ⟨List.mem_cons_of_mem _ hx, by rw [hrdi]; exact hne2 x hx⟩) hb (fun t ht => ?_)
    fun d2 h => ⟨fresh2_none (by decide), loop_al rfl rfl hg2 hG.g51 hG.g53 hG.g54, c, ps, cl, ptr, ⟨⟨⟨hC.lad.mu, hC.lad.arr, hC.lad.cnt, hC.lad.al, hC.lad.len, hC.lad.size, hC.lad.caps⟩, hC.ood, hC.count, hC.al, hC.done, hC.le, hC.ptrs⟩, hG.lt, hG.src, hG.pos, hG.g51, hG.g52, hG.g53, hG.g54, hG.g58, hG.g59⟩, rfl, hne, hal, ?_⟩)
    fun st2 h => h.elim (fun h => ?_) fun h => .done _ (.inr h)
  · refine ⟨?_, Fragment.not_scratchRet_of_offStack hE.rtPre.1 hreg.1 (inRange_lt hi)⟩
    rintro (h1 | h1 | ⟨_, h1, _⟩)
    · exact hreg.2.1 i hi h1
    · have h2 := hpm i hi
      rw [Option.isNone_iff_eq_none.mp h1] at h2; cases h2
    · cases h1
  · exact copy_in (Nat.le_succ_of_le (Nat.le_of_lt hG.lt)) hC.lad.size.2.2 t ht
  · rw [hrdi, hbytes] at h; exact h
  · exact (slot_step hp hS hE hn h).mono fun _ h => .inl h

/-- **One turn of the loop.** -/
theorem loop_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c198 (Q198 rt S σ0 a m0 i) g st) :
    Eventually (step1 Host.exe) (fun st => ((∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 (i + 1)) g st) ∨ ∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, hC, rfl, hi, h51, h52, h53, h54, hH⟩ := hA.p
  obtain ⟨cl, ptr, hs⟩ := claim_src hE hi
  have ld := fun {o n : Nat} (ho : o + 8 ≤ 56) hu => claim_load (k := k) (n := n) hE (A := c198) rfl h53 hi hH (o := o) ho hu
  have l8 := ld (by decide) hs.ptrAt
  have l16 := ld (by decide) hs.lenAt
  have l24 := ld (by decide) hs.offAt
  have hv0 := hs.val 0 (by decide)
  have hv1 := hs.val 1 (by decide)
  have hv2 := hs.val 2 (by decide)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hv0 hv1 hv2
  have l32 := ld (o := 32) (by decide) hv0
  have l40 := ld (o := 40) (by decide) hv1
  have l48 := ld (o := 48) (by decide) hv2
  refine hA.walk hp w198 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  iterate 2
    have len0 : cl.lowPoint.length = 0 := by
      have h := (test_zero hcd.2.1).mp rfl
      change (c198.envAt k g st.data).load 6 16 8 = 0 at h
      rw [l16] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.lenAt.1] at this
      exact this
    have hC' : Copied a m0 g c (ps ++ [((8 : BitVec 64), cl)]) := hC.add hs hi ⟨by decide, by decide, fun _ => rfl⟩
    have hb0 : ptBlocks (ps ++ [((8 : BitVec 64), cl)]) = ptBlocks ps := by rw [ptBlocks_append, ite_eq_right (by rw [len0]; decide), List.append_nil]
    have ht0 : ptText (ps ++ [((8 : BitVec 64), cl)]) = ptText ps := by rw [ptText_append, ite_eq_right (by rw [len0]; decide), List.append_nil]
    have hH' : HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [((8 : BitVec 64), cl)])) (slotText (g 45) ps ++ (ptText (ps ++ [((8 : BitVec 64), cl)]) ++ ladText a g)) st.data := by
      rw [copyBlocks, hb0, ht0]; exact hH
    have hv : [Sym.load 6 16 8, .lit 8, .load 6 16 8, .load 6 24 8, .load 6 32 8, .load 6 40 8, .load 6 48 8].map (·.eval (c198.envAt k g st.data)) = (claimWords 8 cl).map (BitVec.ofNat 64) := by
      show [(c198.envAt k g st.data).load 6 16 8, 8#64, (c198.envAt k g st.data).load 6 16 8, (c198.envAt k g st.data).load 6 24 8, (c198.envAt k g st.data).load 6 32 8, (c198.envAt k g st.data).load 6 40 8, (c198.envAt k g st.data).load 6 48 8] = _
      rw [l16, l24, l32, l40, l48]; rfl
    have hst := store hE hS hA hm ⟨by rw [Cut.regions_get]; exact congrArg (fun x => some (x, 56)) h54, rfl⟩ (by decide +kernel) (by decide +kernel) hv (src_words hs) (Nat.le_of_lt hi) hC.lad.size.2.2 hH'
    first
    | exact .done _ (.inl (after_store hE hS hn hA hm (by decide +kernel) hC' hi h51 h52 h53 h54 hst (b := true) hcd.1 hpc e221b (by decide +kernel)))
    | exact .done _ (.inl (after_store hE hS hn hA hm (by decide +kernel) hC' hi h51 h52 h53 h54 hst (b := false) hcd.1 hpc e198b (by decide +kernel)))
  · have hg2 : g 2 = a.claims := (hA.fixed.regs .rcx).trans hE.rcx
    have pos : 0 < cl.lowPoint.length := Nat.pos_of_ne_zero fun h => by
      have h2 : (c198.envAt k g st.data).load 6 16 8 = 0 := by rw [l16, h]; rfl
      exact absurd ((test_zero hcd.1).mpr h2) (by decide)
    have hnw := hs.pt.1
    unfold NoWrap at hnw
    have h0p : 24 * cl.lowPoint.length < 2 ^ 64 := by omega
    have e24 : BinOp.add.apply .W64 (BinOp.mul.apply .W64 ((c198.envAt k g st.data).load 6 16 8) 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 ((c198.envAt k g st.data).load 6 16 8) 8#64) 2#64) = BitVec.ofNat 64 (24 * cl.lowPoint.length) := by
      rw [l16, mul64, mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (24 * cl.lowPoint.length) := (hm.regs .rdi _ rfl).trans e24
    have hrn : (reg st1.data .rdi).toNat = 24 * cl.lowPoint.length := by rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0p]
    have hH1 := heap_frame hE hS hA (by decide +kernel) hm (by decide +kernel) hH
    have hb : BornIn c198 g (copyBlocks a g c ps) := fun r hr b n hrn' => by
      have hr : r = 7 := by simpa [c198] using hr
      subst hr
      have hrn' : some (g 54, 56) = some (b, n) := hrn'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrn')
      exact ⟨_, List.mem_cons_self, fun i hi' => by rw [h54, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt (by simp only; omega)⟩
    refine Eventually.bind (malloc_call (Stp := Stp) (P' := Q209 k rt S σ0 a m0 ps.length) hmal hStp hSg hE (fun _ h => no_old h) hA hm hpc rfl e209 (by decide +kernel) hH1 hb (by rw [hrn]; omega)
      fun d2 h => ⟨fresh2_none (by decide), loop_al rfl rfl hg2 h51 h53 h54,
        c, ps, cl, ptr, ⟨⟨⟨hC.lad.mu, hC.lad.arr, hC.lad.cnt, hC.lad.al, hC.lad.len, hC.lad.size, hC.lad.caps⟩, hC.ood, hC.count, hC.al, hC.done, hC.le, hC.ptrs⟩, hi, hs, pos, h51, h52, h53, h54, l16, l24⟩, rfl, e24, ?_, ?_⟩) fun st2 h => ?_
    · show (c198.envAt k g st.data).load 6 8 8 = _
      rw [l8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hrn] at h
      exact h.elim (fun h => .inl ⟨h.1, h.2.1⟩) fun ⟨h1, h2, h3⟩ => .inr ⟨h1, h2 3 (by decide) (by omega), h3⟩
    · exact h.elim (fun h => point_step hp hcpy hSg hE hn hStp h) fun h => .done _ (.inr h)

/-- **The whole loop**, from claim `i` on. -/
theorem copy_run (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp) :
    ∀ r i, i + r = a.rest.length → ∀ {g : Nat → BitVec 64} {st : MachineState}, AtC a m0 k c198 (Q198 rt S σ0 a m0 i) g st →
      Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st
  | 0, i, hr, g, st, hA => by
    obtain ⟨_, _, _, h1, h2, -⟩ := hA.p
    omega
  | r + 1, i, hr, g, st, hA => by
    refine Eventually.bind (loop_step hp hmal hcpy hSg hE hn hStp hA) fun st h => ?_
    rcases h with (⟨g, h⟩ | h) | h
    · exact copy_run hp hmal hcpy hSg hE hn hStp r (i + 1) (by omega) h
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- **From the ladder's end to the copied claims**, or a refused allocation. -/
theorem copied_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st := by
  refine Eventually.bind (to_c169 hp hmal hStp hSg hE hn hA) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  refine Eventually.bind (from_c169 hp (by omega) hE hn hStp h) fun st h => ?_
  rcases h with (⟨g, h⟩ | h) | h
  · exact copy_run hp hmal hcpy hSg hE hn hStp a.rest.length 0 (Nat.zero_add _) h
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

end
end

#guard_axioms copied_step

end ProverAsm.Whir.X64.PcsOpen
