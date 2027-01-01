module

public import ProverAsm.Commit.X64.Rows.BrLink

/-!
# `rows`: what a dispatch may read and write, at any of its sites

`AtSite`: the memory at a dispatch since the entry of `rows`, and blocks `L` that the call holds. The lemmas give the
premises of the dispatch's theorem: the bytes of the blocks, of the arguments and of the frame are bytes that the job's
claims may read (`AtSite.block`, `AtSite.region`, `AtSite.frame`), and an output in one block is one that they may write
(`AtSite.outOk`, `AtSite.outRo`).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.RowsDisp (Call PubSite Far OutOk OutRo ArgOk)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S N start n nt : Nat} {σ0 σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat}
  {ev tb : BitVec 64} {m0 : MachineData} {L bs : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat}
  {W O : BitVec 64 → Prop} {d : DataMem} {X : PubSite}

/-- **At a dispatch**: the memory `d` since the entry, and the blocks `L`, live and none a line of a scratch. -/
structure AtSite (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (N start n : Nat) (lane : Nat → Array K) (msg : List K) (ps : List Nat) (m0 : MachineData)
    (L : List (BitVec 64 × Nat)) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (bs : List (BitVec 64 × Nat))
    (W : BitVec 64 → Prop) (d : DataMem) : Prop where
  pre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0
  more : RowsMore S σ0 T pool wp sc N n ps m0
  stack : 608 ≤ S
  ctx : Ctx 608 S [] σ0 m0
  since : Since rt S σ0 T pool wp cell sc m0 σ ls bs W { m0 with dmem := d }
  wr : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ RtMem σ0 T sc.lines m0.dmem q
  live : ∀ b ∈ L, b ∈ σ.live
  new : ∀ b ∈ L, ∀ j < b.2, RtMem σ0 T sc.lines m0.dmem (b.1 + BitVec.ofNat 64 j)
  noline : ∀ b ∈ L, ∀ i < T, b ≠ lineBlock (ls i)

namespace AtSite
variable (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
include h

/-- **A byte of one of the blocks**: data memory, off all that a dispatch may write. -/
theorem block {b : BitVec 64 × Nat} (hb : b ∈ L) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    RtMem σ0 T sc.lines m0.dmem q ∧ (d.get? q).isSome ∧ ¬σ.own q ∧ GotApart q 1 ∧ ¬scratchRet m0 S q ∧
      ¬InRegions ({ sc with lines := ls }.regions T) q ∧
      ¬(DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧
      (2 ≤ T → ¬ThreadRo q) := by
  have hla := h.since.disp.1.2.1
  have hbl := h.live b hb
  obtain ⟨hmap, hnw, -⟩ := hla.2.2 b hbl
  obtain ⟨i, hi, he⟩ := InRange.exists hq
  have hrt : RtMem σ0 T sc.lines m0.dmem q := by rw [he]; exact h.new b hb i hi
  refine ⟨hrt, by rw [he]; exact hmap i hi, by rw [he]; exact hla.1 b hbl i hi, fun l hl j hj hx => ?_, fun hx => ?_,
    fun ⟨r, hr, hx⟩ => ?_, fun hx => ?_, fun hT hx => ?_⟩
  · refine h.since.disp.1.2.2.2.1 b hbl l hl j hj ?_
    rw [BarFix.one hx]
    exact hq
  · obtain ⟨hm, ho⟩ := stack_ok h.ctx hx
    rcases hrt with hr | hr | ⟨i, hi, hr⟩
    · exact ho hr
    · exact not_none_of_some hm hr
    · exact h.more.dispatch.2.1 q (Ood.inScratch_regions hi (.inr hr)) hx
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (tls_safe h.pre h.more hi (.inl hx)).rt hrt
    · rw [List.mem_singleton.mp hr] at hx
      have hjl : lineBlock (ls i) ∈ σ.live := (h.since.disp.2.2.1.1.2.2.2.1 i hi).2.1 (by
        unfold InRange lineBlock lineBytes at hx
        dsimp only at hx ⊢
        omega)
      exact live_not_both hla hbl hjl (h.noline b hb i hi) hq hx
  · have hr := h.since.back_reads hx
    exact (shared_safe h.pre hr (reads_mapped h.pre hr)).rt hrt
  · obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := h.pre
    obtain ⟨-, hb, -, he, -⟩ := hsh.2.2.2.2.1 hT q hx
    exact not_rtMem ((hsh.2.2.2.2.2 hT).1 q (.inr hx)) hb he hrt

omit h in
/-- The call of the dispatch. -/
abbrev call (_ : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d) (nt : Nat) : Call :=
  siteCall rt S σ T pool wp cell sc ls nt m0 d

/-- No byte of a block is `IN_TASK`'s. -/
theorem notTask {q : BitVec 64} (hq : RtMem σ0 T sc.lines m0.dmem q) : q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel :=
  fun he => h.more.inTask.not_rt (by rw [he] at hq; exact hq)

theorem outOk (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q) : OutOk (h.call nt) O where
  own := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.1
  stack := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.2.2.1
  scr := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.2.2.2.1
  pool := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.2.2.2.2.1
  task := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact h.notTask (h.block hb hq).1
  some := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.1

theorem outRo (hX : (X.vtl, X.tramp) ∈ rowsVtables) (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q) :
    OutRo (h.call nt) X O where
  got := fun q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.2.1
  ro := fun hT q hq => by obtain ⟨b, hb, hq⟩ := hO q hq; exact (h.block hb hq).2.2.2.2.2.2.2 hT
  vt := fun q hq hx => by
    obtain ⟨b, hb, hq⟩ := hO q hq
    exact (h.more.ro (addrOf X.vtl + BitVec.ofNat 64 vtableCall, 8)
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, hX, rfl⟩)) q hx).1.not_rt (h.block hb hq).1

/-- **A byte off all that a dispatch may write, which is not `IN_TASK`'s**, is one that the claims may read. -/
theorem far (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q) {q : BitVec 64} (hb : RowsByte S σ0 T pool wp sc m0 q)
    (ht : q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel) : Far (h.call nt) O q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.since.byte h.pre hb
  exact ⟨h2, h4, h3, h5, h6, ht, fun hx => by
    obtain ⟨b, hbL, hq⟩ := hO q hx
    exact hb.not_rt (h.block hbL hq).1, h1⟩

/-- A byte of a block that is not the output's. -/
theorem farBlock {b : BitVec 64 × Nat} (hb : b ∈ L) {q : BitVec 64} (hq : InRange b.1 b.2 q) (hno : ¬O q) :
    Far (h.call nt) O q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h.block hb hq
  exact ⟨h3, h5, h4, h6, h7, h.notTask h1, hno, h2⟩

theorem site (hnt : nt ≤ 2 ^ 62) (hX : (X.vtl, X.tramp) ∈ rowsVtables) :
    ProverX64V3Clmul.Ntt.RowsDisp.Pre X (h.call nt) :=
  h.since.pre h.pre h.more h.wr h.stack hnt hX

/-- **A range of the frame** off what the site writes. -/
theorem frame {o c : Nat} (hc : 0 < c) (h1 : 16 ≤ o) (h2 : o + c ≤ 616)
    (hw : ∀ x ∈ X.wr ++ X.pre, 0 < x.2 ∧ x.1 + x.2 ≤ 616 ∧ (x.1 + x.2 ≤ o ∨ o + c ≤ x.1)) :
    NoWrap (off (rspOf m0 - BitVec.ofNat 64 608) o) c ∧
      ∀ q, InRange (off (rspOf m0 - BitVec.ofNat 64 608) o) c q → (h.call nt).Reads X O q := by
  obtain ⟨hS0, hS1⟩ := h.ctx.stack
  have hhS := h.stack
  have h608 := rsp_sub (x := rspOf m0) (n := 608) (by omega)
  have hfnw : NoWrap (rspOf m0 - BitVec.ofNat 64 608) 616 := by unfold NoWrap; omega
  obtain ⟨e1, e2, e3⟩ := sub_range hfnw h2 hc
  have key : ∀ x ∈ X.wr ++ X.pre, ∀ q, InRange (off (rspOf m0 - BitVec.ofNat 64 608) o) c q →
      ¬InRange (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 x.1) x.2 q := fun x hx q hq hin => by
    obtain ⟨h3, h4, h5⟩ := hw x hx
    obtain ⟨g1, g2, -⟩ := sub_range hfnw (o := x.1) (c := x.2) h4 h3
    have hin : InRange (off (rspOf m0 - BitVec.ofNat 64 608) x.1) x.2 q := hin
    rw [NativeRustcX64.Sym.inRange_iff g1, g2] at hin
    rw [NativeRustcX64.Sym.inRange_iff e1, e2] at hq
    omega
  refine ⟨e1, fun q hq => .inl ⟨e3 q hq, ?_, fun ⟨x, hx, hin⟩ => key x (List.mem_append_left _ hx) q hq hin,
    fun ⟨x, hx, hin⟩ => key x (List.mem_append_right _ hx) q hq hin⟩⟩
  rw [NativeRustcX64.Sym.inRange_iff e1, e2] at hq
  show (rspOf m0 - BitVec.ofNat 64 608).toNat + 16 ≤ _
  omega

/-- **A region of the arguments but the result, or a table.** -/
theorem region (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    {r : BitVec 64 × Nat} (hr : r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables).tail)
    (hm : ∀ i < r.2, (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Far (h.call nt) O q := by
  have hr8 : (reg m0 .r8).toNat = msg.length := by
    obtain ⟨-, -, -, -, ev, tb, -, -, hr8, -⟩ := h.pre
    exact hr8
  have hnw : NoWrap r.1 r.2 := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact (hR.entry (List.mem_of_mem_tail hr)).1.1
  refine ⟨hnw, fun q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := InRange.exists hq
  refine h.far hO (region_byte h.pre hN hr hq (hm i hi)) fun he => h.more.itArgs ev tb hN ?_
  rw [hr8, ← he]
  exact ⟨r, List.mem_of_mem_tail hr, hq⟩

theorem argOk (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q) : ArgOk (h.call nt) O := by
  have hA : (h.call nt).fr 616 = off (rspOf m0) 8 := AtJob.arg_addr
  have hb := fun q (hq : InRange ((h.call nt).fr 616) 8 q) => h.more.argByte q (hA ▸ hq)
  have hs := fun q hq => h.since.byte h.pre (hb q hq)
  exact
    { nw := by rw [hA]; exact h.more.arg.1.1
      own := fun q hq => (hs q hq).2.1
      stack := fun q hq => (hs q hq).2.2.2.1
      scr := fun q hq => (hs q hq).2.2.2.2.1
      pool := fun q hq => (hs q hq).2.2.2.2.2
      out := fun q hq hx => by
        obtain ⟨b, hbL, hx⟩ := hO q hx
        exact (hb q hq).not_rt (h.block hbL hx).1
      task := fun q hq he => h.more.itArg (by
        rw [he, hA] at hq
        exact hq)
      some := fun j hj => (hs _ (inRange_ofNat hj (by decide))).1 }

end AtSite

end

end

end ProverAsm.Commit.X64.Rows
