module

public import ProverAsm.Runtime.X64.Topology.Inner.Kit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit

/-!
# The two callers of the file functions: the entry, buffers and headers

- `Ctx.start`: the prologue's walk.
- `St.same`, `St.wrF`: a stretch that only reads, and one that writes a piece of the frame (`PerfCores`' kits).
- `St.bufC`, `St.bufRd`: the bytes of a buffer, for a callee and for a loop; `St.apart2`: two blocks share no byte.
- `vecW`, `vecW_at`, `vecW_ws`: a header's three words in the state, and as a `Vec`.
- `St.call_hdr`: a callee leaves a header's byte that it does not write.
- `St.opts`: the options of `File::open` in the frame. `gt64`, `ule64`, `ugt64`: a branch as a fact on numbers.
-/

namespace ProverAsm.Runtime.Topo.Inner

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- The words of a `Vec`'s header, the `g`th. -/
abbrev vecW (g : Nat) (P C E : BitVec 64) : List (Nat × Nat × BitVec 64) := [(g, 0, C), (g, 8, P), (g, 16, E)]

/-- The first word of the options to read a file: no flags of its own, the mode `438`. -/
abbrev optW : BitVec 64 := BitVec.ofNat 64 1881195675648

end

public section

section
variable [Host] {rt : Runtime} {S F k : Nat} {σ0 : RtState} {tb : BitVec 64} {take R : List Blk}
  {gs : List (BitVec 64)} {m0 : MachineData} {code : List Directive} {jt : List (Nat × Nat)}

/-- **The prologue**, from the entry: the words `ws` of the headers are the caller's. -/
theorem Ctx.start (c : Ctx rt S F σ0 tb take R gs m0) {cuts : List Nat} {sizes ro : List Nat}
    {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts 0 (wst sizes ro regs [] [] al) = some lv) (Rs : List Blk)
    (ws : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat))
    (hws : ∀ q ∈ ws, q.1 < gs.length ∧ q.2.1 + 8 ≤ 24 ∧
      WordAt m0.dmem (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat)
    (hr : AllOf (fun p ↦ m0.regs.get64 p.1 =
      p.2.eval (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec)) regs)
    (hR : ∀ r ∈ Rs, RdOk S gs m0 m0 r)
    (ha : AllOf (fun p ↦ p.1.eval (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec) =
      (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', (lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) →
        lf.S.reg .rbp = some (.ptr 0 ((F - 8 : Nat) : Int)) → pushedOk F (pu F) lf.S = true →
          St rt S F σ0 take R gs m0 8 σ0 take [] ws st'.data) →
      Match (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec) lf.S st'.data →
      CondsOk (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec) lf.conds →
      lf.stop.Ok (wenv F m0 (hdr gs ++ []) Rs m0 (Host.addrOf (k + 0)).toBitVec) k st' →
      (∀ p, Zone σ0 take m0 p → st'.data.dmem.get? p = m0.dmem.get? p) → Eventually (step1 Host.exe) Q st') lv)
    (hj : retsTo 0 lv = true := by decide +kernel)
    (hro : ro = List.range' ((hdr gs ++ []).length + 1) Rs.length := by rfl)
    (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (hdr gs ++ [] ++ Rs)) := by sizes)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true := by decide +kernel)
    (hlo : limOk F ((hdr gs ++ ([] : List Blk)).map (·.2)) lim = true := by rfl) (hmg : missG ws lim = true := by rfl) :
    Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hk0 : KeptOff (Zone σ0 take m0) m0.dmem m0.dmem := kept_start
  have hWw : ∀ w ∈ hdr gs ++ [], Win S m0 m0 w := fun w hw ↦ by
    rw [List.append_nil] at hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact c.hdr_win hk0 hg
  have hpw : (hdr gs ++ ([] : List Blk)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    rw [List.append_nil]
    exact List.pairwise_map.mpr c.pw
  have hB0 : Body rt σ0 take (Wr S gs m0) R m0 σ0 take m0 := Body.start c.pre c.live
  refine wstep (j := 0) (st := ⟨m0, Host.addrOf (k + 0)⟩) hp hw (wenv_wf c.stk c.hF (stack_kept hk0 c.pre c.ok.2.2) (fun r hr ↦ ?_) hpw
    fun w hw r hr ↦ ?_) rfl hj hro hsz hr trivial (fun _ h ↦ nomatch h) ha trivial lim hlim
    fun lf hlf st' h' hk' hs ↦ ?_
  · exact (List.mem_append.mp hr).elim (hWw r) fun hr ↦ (hR r hr).1
  · rw [List.append_nil] at hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact (hR r hr).2 g hg
  obtain ⟨hm, hc, hpc'⟩ := h'
  have hin : ∀ w ∈ hdr gs ++ [], ∀ p, InRange w.1 w.2 p → Wr S gs m0 p := fun w hw p hp ↦ by
    rw [List.append_nil] at hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact .inr (.inl ⟨g, hg, hp⟩)
  refine mem_of_allOf cont hlf st' (fun h1 h2 h3 ↦ ⟨hB0.leaf c.wr c.stk c.hF hWw hk' hs hlo (Nat.le_refl _)
    (fun _ h ↦ .inl h) fun w hw p hp ↦ .inl (hin w hw p hp), Fr.start c.stk c.hF hWw c.ok.1.2.1 hm hs hlo h1 h3 rfl,
    (hm.regs .rbp _ h2).trans (eval_ptr (sz := F + 8) rfl (F - 8)), hdr_miss c hWw hpw hws hs hlo hmg⟩) hm hc hpc'
    fun p hz ↦ hs p fun h ↦ ?_
  rcases inLim hlo h with h | ⟨w, hw, h⟩
  · have h1 := c.stk.1
    have h2 := c.hF
    refine (c.wr.1 p (.inl ((scratch_iff h1).mpr ?_))).2 hz
    rw [fr_toNat c.stk c.hF] at h
    omega
  · exact (c.wr.1 p (hin w hw p ((Sym.inRange_iff (hWw w hw).2.2.1).mpr h))).2 hz

end

section
variable [Kraken.Labels] {rt : Runtime} {S S' F d : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64}
  {take R L L' tk gv : List Blk} {gs : List (BitVec 64)} {m0 m m' m1 m2 : MachineData}
  {ex ex' : List (Nat × BitVec 64)} {ws ws' : List (Nat × Nat × BitVec 64)} {G : BitVec 64 → Prop}
  {cl : List Reg64} {p q P C E g : BitVec 64} {cap n : Nat}

/-- A stretch that only reads. -/
theorem St.same (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hk : PerfCores.Kp cl m m')
    (hc : (cl.contains .rsp || cl.contains .rbp) = false) : St rt S F σ0 take R gs m0 d σ L ex ws m' := by
  rw [Bool.or_eq_false_iff] at hc
  exact ⟨h.body.congr hk.mem, ⟨(hk.regs .rsp hc.1).trans h.frm.rsp, fun q hq ↦ by rw [hk.mem]; exact h.frm.saved q hq,
    fun r hr ↦ (nomatch hr), hk.df.trans h.frm.df⟩, (hk.regs .rbp hc.2).trans h.rbp, fun q hq ↦ by
      rw [hk.mem]; exact h.wds q hq⟩

/-- A stretch that writes in the piece `(o, len)` of the frame. -/
theorem St.wrF (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0)
    (hk : PerfCores.Wr cl G m m') (hc : (cl.contains .rsp || cl.contains .rbp) = false) {o len : Nat}
    (hG : ∀ p, G p → InRange (fr F m0 + BitVec.ofNat 64 o) len p) (hlen : o + len ≤ F)
    (hf : fsOk F (kept F ex) [(o, len)] = true := by rfl) : St rt S F σ0 take R gs m0 d σ L ex ws m' ∧
      ∀ p, InBlks L p → m'.dmem.get? p = m.dmem.get? p := by
  rw [Bool.or_eq_false_iff] at hc
  have hin : ∀ p, G p → ∃ i < len, p = fr F m0 + BitVec.ofNat 64 (o + i) := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off (hG p hp)
    exact ⟨i, hi, addr_add _ _ _⟩
  have hw : ∀ p, G p → Wr S gs m0 p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := hin p hp
    have h1 := c.stk.1
    have h2 := c.stk.2.1
    have h3 := c.hF
    refine .inl ((scratch_iff h1).mpr ?_)
    rw [fr_off c.stk c.hF (by omega)]
    omega
  refine ⟨⟨h.body.write c.wr hk.kept hk.same fun p hp ↦ .inl (hw p hp), ⟨(hk.regs .rsp hc.1).trans h.frm.rsp,
    fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), hk.df.trans h.frm.df⟩, (hk.regs .rbp hc.2).trans h.rbp, fun q hq ↦ ?_⟩,
    fun p hp ↦ hk.same p fun hg ↦ (c.wr.1 p (hw p hg)).2 (h.body.zone p hp)⟩
  · refine (h.frm.saved q hq).of_agree fun i hi ↦ hk.same _ fun hp ↦ ?_
    rw [addr_add] at hp
    exact fs_miss c hf (mem_kept hq) hi (List.mem_singleton_self (o, len)) (hG _ hp)
  · obtain ⟨h1, h2, h3⟩ := h.wds q hq
    refine ⟨h1, h2, h3.of_agree fun i hi ↦ hk.same _ fun hp ↦ ?_⟩
    rw [addr_add] at hp
    obtain ⟨-, h4, h5⟩ := c.hdr_byte h1 (o := q.2.1 + i) (by omega)
    obtain ⟨y, hy, he⟩ := inRange_off h4
    obtain ⟨j, hj, he'⟩ := hin _ hp
    refine ((c.hs _ h5).1.1.1.2.2 y hy).2 ?_
    rw [← he, he']
    exact frame_scr c.stk c.hF (by omega)

/-- The blocks in another order. -/
theorem St.perm (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hL : L.Perm L') :
    St rt S F σ0 take R gs m0 d σ L' ex ws m := ⟨h.body.leak (tk := []) hL, h.frm, h.rbp, h.wds⟩

/-! ## Buffers -/

omit [Kraken.Labels] in
theorem mem_buf (hn : 0 < cap) : (p, cap) ∈ bufBlk p cap := by
  rw [bufBlk, ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- A buffer's byte is one of its block. -/
theorem St.buf_self (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) {i : Nat}
    (hi : i < cap) : InBlks (bufBlk p cap) (p + BitVec.ofNat 64 i) := by
  have hm := mem_buf (p := p) (cap := cap) (by omega)
  exact ⟨_, hm, Hrk.inRange_at (h.body.at_.2.1.2.2 _ (h.body.mem_live (hb _ hm))).2.1 hi⟩

theorem St.buf_in (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) {i : Nat}
    (hi : i < cap) : InBlks L (p + BitVec.ofNat 64 i) :=
  let ⟨b, h1, h2⟩ := h.buf_self hb hi
  ⟨b, hb b h1, h2⟩

/-- A buffer's first bytes as a callee's. -/
theorem St.bufC (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : n ≤ cap) : CallerBytes σ S' m p n := by
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · have : n = 0 := by omega
    subst this
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt p.isLt, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · have := h.blkC c hS (hb _ (mem_buf h0)) (o := 0) (n := n) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A buffer is readable. -/
theorem St.bufRd (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) :
    PerfCores.Rd m.dmem p cap := by
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · subst h0
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt p.isLt⟩
  · have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live (hb _ (mem_buf h0)))
    exact ⟨hl.1, hl.2.1⟩

/-- A buffer has fewer than `2 ^ 63` bytes. -/
theorem St.buf_lt (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) : cap < 2 ^ 63 := by
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · omega
  · exact Nat.lt_trans (h.body.at_.2.1.2.2 _ (h.body.mem_live (hb _ (mem_buf h0)))).2.2.2.1 (by decide)

/-- **Blocks held at once share no byte.** -/
theorem St.apart2 (h : St rt S F σ0 take R gs m0 d σ L ex ws m) {A B : List Blk} (hL : L.Perm (A ++ B))
    (hA : InBlks A p) : ¬ InBlks B p := fun ⟨b, hb, hp⟩ ↦ by
  obtain ⟨a, ha, hq⟩ := hA
  obtain ⟨K, hK⟩ := h.body.live
  have hall := hK.trans (hL.append_right _)
  have hpw := (List.Perm.pairwise_iff (R := fun x y : Blk ↦ Apart x.1 x.2 y.1 y.2) (fun h ↦ Or.symm h) hall).mp
    h.body.at_.2.1.2.1
  have hab := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 a ha b hb
  have la := h.body.mem_live (hL.mem_iff.mpr (List.mem_append_left _ ha))
  have lb := h.body.mem_live (hL.mem_iff.mpr (List.mem_append_right _ hb))
  exact not_inRange_of_apart (h.body.at_.2.1.2.2 _ la).2.1 (h.body.at_.2.1.2.2 _ lb).2.1 hab hq hp

/-- A header is apart from a buffer. -/
theorem St.hdr_buf (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (hg : g ∈ gs) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : n ≤ cap) (h0 : 0 < n) : Apart g 24 p n := by
  have h1 := (h.gOut c hS hg).2
  have h2 := h.bufC c hS hb hn
  refine (apart_of_off h0 (by decide) h2.2.1 (c.hs g hg).1.1.1.2.1 fun i hi hq ↦ ?_).symm
  exact (c.hdr_zone hg hq).2 (h.body.zone _ (h.buf_in hb (by omega)))

/-- A header is apart from the frame. -/
theorem Ctx.hdr_fr (c : Ctx rt S F σ0 tb take R gs m0) (hg : g ∈ gs) {o : Nat} (h0 : 0 < n) (ho : o + n ≤ F + 8) :
    Apart g 24 (fr F m0 + BitVec.ofNat 64 o) n := by
  have h1 := c.stk.1
  have h2 := c.stk.2.1
  have h3 := c.hF
  refine apart_of_off (by decide) h0 (c.hs g hg).1.1.1.2.1 ?_ fun i hi hq ↦ ?_
  · unfold NoWrap
    rw [fr_off c.stk c.hF (by omega)]
    omega
  · obtain ⟨j, hj, he⟩ := inRange_off hq
    refine ((c.hs g hg).1.1.1.2.2 i hi).2 ?_
    rw [he, addr_add]
    exact frame_scr c.stk c.hF (by omega)

/-! ## Headers -/

omit [Kraken.Labels] in
/-- A word of 8 bytes is one of 64 bits. -/
theorem word_bv {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : ∃ x : BitVec 64, x.toNat = v := by
  have h1 := wordOf_lt_pow d a 8
  rw [h.2] at h1
  exact ⟨BitVec.ofNat 64 v, PerfCores.nlit (Nat.lt_of_lt_of_eq h1 (by decide))⟩

omit [Kraken.Labels] in
theorem add0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

/-- A header's words make a `Vec`. -/
theorem vecW_at {i : Nat} (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hw : ∀ q ∈ vecW i P C E, q ∈ ws)
    (hg : gs.getD i 0 = g) (hle : E.toNat ≤ C.toNat) : VecAt m.dmem g P C.toNat E.toNat := by
  have h1 := (h.wds _ (hw (i, 0, C) (by simp))).2.2
  have h2 := (h.wds _ (hw (i, 8, P) (by simp))).2.2
  have h3 := (h.wds _ (hw (i, 16, E) (by simp))).2.2
  simp only [hg, add0] at h1 h2 h3
  exact ⟨h1, h2, h3, hle⟩

omit [Kraken.Labels] in
/-- A `Vec`'s words. -/
theorem vecW_ws {i : Nat} {d : DataMem} (h : VecAt d g P C.toNat E.toNat) (hi : i < gs.length) (hg : gs.getD i 0 = g) :
    ∀ q ∈ vecW i P C E, q.1 < gs.length ∧ q.2.1 + 8 ≤ 24 ∧
      WordAt d (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat := fun q hq ↦ by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨hi, show 0 + 8 ≤ 24 by decide, ?_⟩
    simp only [hg, add0]
    exact h.1
  · refine ⟨hi, show 8 + 8 ≤ 24 by decide, ?_⟩
    simp only [hg]
    exact h.2.1
  · refine ⟨hi, show 16 + 8 ≤ 24 by decide, ?_⟩
    simp only [hg]
    exact h.2.2.1

/-- More words of the headers. -/
theorem St.withW (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (hw : ∀ q ∈ ws', q ∈ ws ∨ (q.1 < gs.length ∧
    q.2.1 + 8 ≤ 24 ∧ WordAt m.dmem (gs.getD q.1 0 + BitVec.ofNat 64 q.2.1) 8 q.2.2.toNat)) :
    St rt S F σ0 take R gs m0 d σ L ex ws' m :=
  ⟨h.body, h.frm, h.rbp, fun q hq ↦ (hw q hq).elim (h.wds q) id⟩

omit [Kraken.Labels] in
/-- A `Vec` where memory agrees. -/
theorem _root_.ProverAsm.Runtime.Topo.VecAt.of_eq {d d' : DataMem} (h : VecAt d g P cap n)
    (he : ∀ p, d'.get? p = d.get? p) : VecAt d' g P cap n :=
  ⟨h.1.of_agree fun _ _ ↦ he _, h.2.1.of_agree fun _ _ ↦ he _, h.2.2.1.of_agree fun _ _ ↦ he _, h.2.2.2⟩

/-- **A callee leaves a byte of a header** that it does not write. -/
theorem St.call_hdr (h : St rt S F σ0 take R gs m0 0 σ L ex ws m1) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (htk : ∀ b ∈ tk, b ∈ L) (hg : g ∈ gs) (hin : InRange g 24 p) (hn : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨hz1, hz2⟩ := c.hdr_zone hg hin
  obtain ⟨y, hy, he⟩ := inRange_off hin
  have hns := ((c.hs _ hg).1.1.1.2.2 y hy).2
  rw [← he] at hns
  refine e.post.2.2.2.1 p ?_
  rintro (h' | h' | (h' | h') | h')
  · exact hz2 (h.body.own _ h')
  · refine hns (c.scr ?_)
    have h1 := c.stk.1
    have hbt := fr_toNat c.stk c.hF
    rw [scratch_iff (by rw [h.rsp0, hbt]; omega), h.rsp0, hbt] at h'
    rw [scratch_iff h1]
    omega
  · exact hn h'
  · obtain ⟨b, hb, h'⟩ := h'
    exact hz2 (h.body.zone _ ⟨b, htk b hb, h'⟩)
  · exact not_isNone_of_isSome (h.body.kept _ hz2 hz1) h'

/-! ## The options of `File::open` -/

omit [Kraken.Labels] in
/-- The low bytes of a word whose number they hold. -/
theorem word_low {d : DataMem} {a : BitVec 64} {k v : Nat} (h : WordAt d a k v) (hn : n ≤ k) (hv : v < 256 ^ n) :
    WordAt d a n v := wordAt_of_digits hv fun _ hi ↦ h.byte (Nat.lt_of_lt_of_le hi hn)

omit [Kraken.Labels] in
/-- The options in memory. -/
theorem read_opts {d : DataMem} {b : BitVec 64} (h1 : WordAt d (b + BitVec.ofNat 64 408) 8 optW.toNat)
    (h2 : WordAt d (b + BitVec.ofNat 64 416) 8 (1#64).toNat) : ReadOpts d (b + BitVec.ofNat 64 408) := by
  have hb : ∀ i < 8, d.get? (b + BitVec.ofNat 64 408 + BitVec.ofNat 64 (8 + i)) =
      some (UInt8.ofNat (1 / 256 ^ i)) := fun i hi ↦ by
    have := h2.byte hi
    rw [addr_add] at this ⊢
    rw [show 408 + (8 + i) = 416 + i by omega]
    exact this
  refine ⟨h1, wordAt_of_digits (by decide) fun i hi ↦ ?_, fun i h9 h14 ↦ ?_⟩
  · have := hb i (by omega)
    rw [← addr_add] at this
    exact this
  · have := hb (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at this
    rw [this]
    have h3 : i - 8 = 1 ∨ i - 8 = 2 ∨ i - 8 = 3 ∨ i - 8 = 4 ∨ i - 8 = 5 := by omega
    rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] <;> rfl

/-- **The options in the frame** as a callee's, whose result is at `o`. -/
theorem St.opts (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {o : Nat} (h0 : 424 ≤ o) (ho : o + 16 ≤ F) (h1 : (408, optW) ∈ ex) (h2 : (416, 1#64) ∈ ex) :
    OptsOk σ S' tb m (fr F m0 + BitVec.ofNat 64 408) (fr F m0 + BitVec.ofNat 64 o) := by
  obtain ⟨h3, -⟩ := h.fOut c hS (o := 408) (n := 16) (by decide) (by decide) (by omega)
  have w1 : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 408) 8 optW.toNat :=
    h.frm.saved (408, optW) (List.mem_append_left _ h1)
  have w2 : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 416) 8 (1#64).toNat :=
    h.frm.saved (416, 1#64) (List.mem_append_left _ h2)
  have hap : Apart (fr F m0 + BitVec.ofNat 64 o) 16 (fr F m0 + BitVec.ofNat 64 408) 16 := by
    unfold Apart
    rw [fr_off c.stk c.hF (by omega), fr_off c.stk c.hF (by omega)]
    omega
  exact ⟨h3.1.1, h3.2, hap, read_opts w1 w2⟩

/-- A word of the frame, as a walk loads it. -/
theorem load_fr {Ws Rs : List Blk} {ret : BitVec 64} {o v : Nat}
    (h : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 o n).eval (wenv F m0 Ws Rs m ret) = BitVec.ofNat 64 v :=
  load_word (congrArg (· + BitVec.ofNat 64 o) (Env.base_eq (n := F + 8) rfl)) h

end

/-- A literal's bound, from the number's. -/
theorem lit_lt [Kraken.Labels] {env : Env} {v n : Nat} (h : (BitVec.ofNat 64 v).toNat < 256 ^ n) :
    ((Sym.lit v).eval env).toNat < 256 ^ n := by
  rw [Sym.eval]
  exact h

/-! ## Branches -/

section
variable [Kraken.Labels] {a b : Sym} {env : Env}

/-- Above, as `ja` tests it. -/
theorem gt64 (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = true) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [SBool.eval, Bool.and_eq_true] at h
  have h1 := le64 (not_true h.1)
  have h2 := of_decide_eq_false (eq64.symm.trans (not_true h.2))
  exact Nat.lt_of_le_of_ne h1 fun h ↦ h2 (BitVec.eq_of_toNat_eq h.symm)

/-- At most, as `jbe` tests it. -/
theorem ule64 (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = true) :
    (a.eval env).toNat ≤ (b.eval env).toNat := by
  rw [SBool.eval, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Nat.le_of_lt (lt64 h)
  · exact Nat.le_of_eq (congrArg BitVec.toNat (of_decide_eq_true (eq64.symm.trans h)))

theorem ugt64 (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = false) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [SBool.eval, Bool.or_eq_false_iff] at h
  have h1 := le64 h.1
  have h2 := of_decide_eq_false (eq64.symm.trans h.2)
  exact Nat.lt_of_le_of_ne h1 fun h ↦ h2 (BitVec.eq_of_toNat_eq h.symm)

end

end

end ProverAsm.Runtime.Topo.Inner
