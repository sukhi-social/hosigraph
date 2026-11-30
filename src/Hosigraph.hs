-- SPDX-License-Identifier: BlueOak-1.0.0
-- |
-- Module      : Hosigraph
-- Description : The compatible numeric-id API of hosigraph.
--
-- In this release the public module still exports the numeric-id API exactly as before.  The same
-- API is also available as "Hosigraph.Internal.Raw" so that a host which truly needs numeric ids
-- can move its imports before a later release makes 'Hosigraph' the host-public-id API.
-- New code should prefer host primary keys and lookup references rather than treating numeric ids
-- as application ids.
--
-- What differs: 'Hosi' is abstract here.  Its fields are only in "Hosigraph.Internal.Raw", and are
-- not promised.
module Hosigraph (module Hosigraph.Internal.Raw) where

import Hosigraph.Internal.Raw hiding (Hosi (..))
import Hosigraph.Internal.Raw (Hosi)
